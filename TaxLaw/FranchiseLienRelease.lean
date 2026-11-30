import TaxLaw.ExciseCollectionSafeguards
import TaxLaw.ExciseReimbursement
import TaxLaw.ExciseReliance

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure FTBEnforcement where
  levyUnderPart102 : Bool
  seizedAfterJeopardyAssessment19081ff : Bool
  saleCostToStateCents : Nat
  debtCents : Nat
  orderedByAdvocate : Bool
  threatensPayerOrFamilyWelfare : Bool
  noReasonableReduction : Bool
  administrativelyIrregular : Bool
  agreement19008ForThisDebt : Bool
  anyAgreementAllowsLevy : Bool
  facilitatesOrBenefitsBoth : Bool
  otherAppropriateBoardFinding : Bool
  seizure : Bool
  writtenExemptionsGiven : Bool
  wageLevy706010ffSince : Option Date
  agreedUncollectible : Bool
  discharged163016 : Bool
  debtSatisfied : Bool
  deriving Repr, ToJson, FromJson
def ordinaryFTBLevy (f : FTBEnforcement) :=
  f.levyUnderPart102 && !f.seizedAfterJeopardyAssessment19081ff
def wageDate (f : FTBEnforcement) :=
  f.wageLevy706010ffSince.any (fun d => d.valid && d.stamp ≥ 19991010)
def wageRelease (f : FTBEnforcement) :=
  !f.seizedAfterJeopardyAssessment19081ff && wageDate f && f.agreedUncollectible &&
    (!f.discharged163016 || f.debtSatisfied)
def ftbRelease (f : FTBEnforcement) :=
  ordinaryFTBLevy f && (f.otherAppropriateBoardFinding || f.saleCostToStateCents > f.debtCents ||
    (f.orderedByAdvocate && f.threatensPayerOrFamilyWelfare) || f.noReasonableReduction ||
    f.administrativelyIrregular || (f.agreement19008ForThisDebt && !f.anyAgreementAllowsLevy) ||
    f.facilitatesOrBenefitsBoth)
def enforcementRows (src : String) (f : FTBEnforcement) : Plan Effect :=
  let ground (b : Bool) := directRow (ordinaryFTBLevy f && b)
  ⟨src,[
    directRow (ftbRelease f) "Release the levy under the board's nonexclusive grounds.",
    ground (f.saleCostToStateCents > f.debtCents) "Sale costs exceed the liability.",
    ground (f.orderedByAdvocate && f.threatensPayerOrFamilyWelfare) "Health or welfare release ordered by Advocate.",
    ground f.noReasonableReduction "Sale proceeds would fail to reduce the debt reasonably.",
    ground f.administrativelyIrregular "Levy issued contrary to administrative procedure.",
    ground (f.agreement19008ForThisDebt && !f.anyAgreementAllowsLevy) "§19008 agreement for this debt without permission to levy.",
    ground f.facilitatesOrBenefitsBoth "Release facilitates collection or serves the taxpayer and state.",
    directRow (f.seizure && !f.seizedAfterJeopardyAssessment19081ff && !f.writtenExemptionsGiven)
      "No sale until written notice of exemptions under CCP §703.010 ff.",
    directRow f.seizedAfterJeopardyAssessment19081ff "Seizure after the specified jeopardy assessment is excluded.",
    directRow (wageRelease f) "Release this salary or wage levy as soon as practicable.",
    directRow (wageDate f) "Wages subject to levy within the operative period."]⟩
def wageExample : FTBEnforcement :=
  ⟨true,false,20,90,false,false,false,false,false,false,false,false,true,true,
    some ⟨2025,4,1⟩,true,true,false⟩
theorem discharge_and_satisfaction :
    wageRelease wageExample = false ∧
    wageRelease {wageExample with debtSatisfied := true} ∧
    ftbRelease {wageExample with agreement19008ForThisDebt := true} := by decide +kernel
def wageExemption (src : String) (p : Nat × IndexAdjustment) : Plan Effect :=
  let covered := p.1 == 10 || p.1 == 11
  levyAdjustmentRows src {p.2 with enforcementUnderPart := covered && p.2.enforcementUnderPart}

structure BusinessLoss where
  errorDate : Date
  claim : ChargeClaim
  unrelatedBusinessEntity : Bool
  ordinaryBusiness : Bool
  usualAndCustomaryCents : Nat
  agencyExtendedThrough : Option Date
  deriving Repr, ToJson, FromJson
def businessClaimDate (b : BusinessLoss) :=
  Procedure.later (California.Statute.plusDays 90 b.errorDate) b.agencyExtendedThrough
def businessError (b : BusinessLoss) :=
  b.unrelatedBusinessEntity && b.claim.chargeDirectlyResulted &&
    [CollectionError.levy,.processing,.collection].contains b.claim.error
def businessTimely (b : BusinessLoss) :=
  b.errorDate.valid && b.agencyExtendedThrough.all Date.valid && b.claim.incurred.valid &&
    b.errorDate.stamp ≤ b.claim.incurred.stamp &&
    b.claim.filedInPrescribedForm.any (fun d => d.valid &&
      b.claim.incurred.stamp ≤ d.stamp && d.stamp ≤ (businessClaimDate b).stamp)
def businessCeiling (b : BusinessLoss) :=
  if businessTimely b && businessError b && b.claim.causedByAgencyError &&
     (assistanceGiven b.claim || b.claim.agencyWaivedForReasonableCause) &&
     b.ordinaryBusiness && b.claim.customaryOrReasonable then
    min (netExpense b.claim) b.usualAndCustomaryCents
  else 0
def franchiseLossRows (src : String) (b : BusinessLoss) : Plan Effect :=
  let q := b.claim
  let lim := businessCeiling b
  ⟨src,[
    [clause (businessError b) False (.instruction "Claim unrelated business charges in the prescribed form, including customary levy compliance and reasonable overdrafts."),
     clause (lim > 0) False (.cents lim)],
    directRow (businessError b && q.causedByAgencyError) "Covered agency error.",
    [clause (assistanceGiven q) False (.instruction "Cooperation and evidence supplied before the error."),
     clause (!assistanceGiven q) q.agencyWaivedForReasonableCause (.instruction "Prior cooperation required unless waived for reasonable cause.")],
    [clause (businessError b) False (.cents (netExpense q))],
    [clause (b.errorDate.valid && b.agencyExtendedThrough.all Date.valid) False (.deadline (businessClaimDate b)),
     clause True False (.instruction "FTB may extend the 90-day period running from the erroneous action."),
     clause (q.received.any Date.valid) False (.deadline (California.Statute.plusDays 30 (q.received.getD b.errorDate))),
     clause q.denied False (.instruction "Notify the claimant in writing of denial reasons.")],
    directRow (businessError b) "Usual and customary charges in the ordinary course of business limit reimbursement."]⟩
def olderError : BusinessLoss := ⟨⟨2024,12,29⟩,bankExample,true,true,7000,none⟩
theorem extension_and_customary_cap :
    businessCeiling olderError = 0 ∧
    businessCeiling {olderError with agencyExtendedThrough := some ⟨2025,4,1⟩} = 7000 ∧
    errorCompensation "30459.4" olderError.claim = some 8000 := by decide +kernel

structure RecordedLien where
  under7150Or7220 : Bool
  proposedOrActualFiling : Date
  alreadyFiled : Bool
  jeopardyAssessment : Bool
  preventiveMail : Option Date
  statesAuthorityEarliestFilingAndRemedies : Bool
  sameDebtInSeveralCounties : Bool
  received : Option Date
  establishedErrorWithSubstantialEvidence : Option Date
  foundMistaken : Bool
  defectiveProcedure : Bool
  earlier19008ForThisDebt : Bool
  agreementPermitsLien : Bool
  findingDate : Option Date
  recordingInformationReceived : Option Date
  holidays : List Date
  blocksLawfulTransaction : Bool
  facilitatesOrBenefitsBoth : Bool
  copiesRequested : Bool
  deriving Repr, ToJson, FromJson
def activeLien (l : RecordedLien) :=
  l.under7150Or7220 && l.proposedOrActualFiling.valid && l.proposedOrActualFiling.year ≥ 1998
def mailClear (l : RecordedLien) :=
  l.jeopardyAssessment || (l.statesAuthorityEarliestFilingAndRemedies &&
    l.preventiveMail.any (fun d => d.valid && civilDay d + 30 ≤ civilDay l.proposedOrActualFiling))
def demonstratedError (l : RecordedLien) :=
  l.received.any fun d => d.valid && l.establishedErrorWithSubstantialEvidence.any
    (fun p => p.valid && Procedure.withinDays (civilDay d) 30 (civilDay p))
def evidenceBeforeFiling (l : RecordedLien) :=
  demonstratedError l && l.establishedErrorWithSubstantialEvidence.any
    (fun p => if l.alreadyFiled then p.stamp < l.proposedOrActualFiling.stamp
              else p.stamp ≤ l.proposedOrActualFiling.stamp)
def contraryAgreement (l : RecordedLien) := l.earlier19008ForThisDebt && !l.agreementPermitsLien
def requiresCorrection (l : RecordedLien) :=
  activeLien l && l.alreadyFiled && (l.foundMistaken || l.defectiveProcedure || contraryAgreement l)
def releaseMailBy (l : RecordedLien) : Option Date := do
  guard (requiresCorrection l && l.holidays.all Date.valid)
  let finding ← l.findingDate
  let info ← l.recordingInformationReceived
  guard (finding.valid && info.valid && l.proposedOrActualFiling.stamp ≤ finding.stamp &&
    l.proposedOrActualFiling.stamp ≤ info.stamp)
  TraderRights.businessAfter (Procedure.later finding (some info)) 7 l.holidays
def correctedLienRows (src : String) (l : RecordedLien) : Plan Effect :=
  let active := activeLien l
  let filed := active && l.alreadyFiled
  let must := requiresCorrection l
  let byDay := releaseMailBy l
  let good := filed && l.facilitatesOrBenefitsBoth
  let now := good && l.blocksLawfulTransaction
  ⟨src,[
    [clause active l.jeopardyAssessment (.instruction "Mail authority, earliest filing date and preventive remedies at least 30 days before filing or recording."),
     clause (active && l.sameDebtInSeveralCounties) l.jeopardyAssessment (.instruction "Send one preliminary notice for the same liability across counties."),
     clause (active && !mailClear l) False (.instruction "The preliminary mailing requirement is unsatisfied.")],
    [clause (active && evidenceBeforeFiling l) False (.instruction "Filing or recording is prohibited."),
     clause (active && demonstratedError l && !evidenceBeforeFiling l) False
       (.review "Check the order of filing and proof. If already filed, determine error and apply the release procedures in (c)."),
     clause (active && l.jeopardyAssessment) False (.instruction "Jeopardy assessment excepted from preliminary notice.")],
    [clause must False (.instruction "Promptly mail release stating filing in error to taxpayer and recording entity."),
     clause byDay.isSome False (.deadline (byDay.getD l.proposedOrActualFiling)),
     clause (must && byDay.isNone) False (.review "Check both dates and holidays for seven working days after the later event."),
     clause (must && l.blocksLawfulTransaction) False (.instruction "Immediately issue release to the appropriate party."),
     clause (must && l.copiesRequested) False (.instruction "Mail a copy to major credit reporting companies in the filing county.")],
    directRow (filed && (l.defectiveProcedure || contraryAgreement l)) "Apply subdivision (c) procedures.",
    directRow (filed && l.defectiveProcedure) "Filing violated administrative procedure.",
    directRow (filed && contraryAgreement l) "Lien followed a protected installment agreement.",
    directRow good "Mail release to the taxpayer and recording entity based on collection or mutual interests.",
    directRow now "Immediately issue the release to the appropriate party.",
    directRow (now && l.copiesRequested) "Immediately mail copies to credit reporting companies, financial institutions or creditors identified with addresses.",
    directRow (active && l.facilitatesOrBenefitsBoth) "FTB retains discretion to release and take appropriate associated action in any such circumstances.",
    directRow active "Apply amendments operative from January 1, 1998."]⟩
def lienError : RecordedLien :=
  ⟨true,⟨2025,2,1⟩,true,false,some ⟨2025,1,2⟩,true,false,
    some ⟨2025,1,3⟩,some ⟨2025,2,2⟩,false,false,true,false,
    some ⟨2025,2,3⟩,some ⟨2025,2,5⟩,[],false,false,true⟩
theorem mail_does_not_preclude_proof :
    mailClear lienError ∧ demonstratedError lienError ∧ requiresCorrection lienError ∧
    evidenceBeforeFiling lienError = false ∧
    evidenceBeforeFiling {lienError with alreadyFiled := false, proposedOrActualFiling := ⟨2025,2,2⟩} ∧
    requiresCorrection {lienError with agreementPermitsLien := true} = false := by decide +kernel
def franchiseSuspension (src : String) (partAndNotice : Nat × LicenseWarning) : Plan Effect :=
  let (p,n) := partAndNotice
  ⟨src,[[clause (p == 11 && ["23301","23301.5","23775"].contains n.sectionUnder) (sufficientWarning n)
    (.instruction "Suspension barred without preliminary mailed notice specifying a definite suspension date at least 60 days later.")]]⟩
end TaxLaw.StateProcedureLaw
