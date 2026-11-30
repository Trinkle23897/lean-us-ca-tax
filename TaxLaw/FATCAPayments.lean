import TaxLaw.FATCAOwners

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure OffshoreCharge where
  withheld : Withheld.Statement
  furtherPassthru : Nat
  agentDue : Nat
  refund : Nat
  refundNoInterest : Bool
  ownerCount : Nat
  reportAccount : Bool
  closeAccount : Bool
  deriving Repr, DecidableEq, ToJson

def assembleWithholding (s t : Withheld.Statement) : Withheld.Statement :=
  ⟨s.chapterThreeIfAloneCents+t.chapterThreeIfAloneCents,s.chapterFourCents+t.chapterFourCents,
   s.additionalChapterThreeCents+t.additionalChapterThreeCents,s.totalCents+t.totalCents,
   s.netCashCents+t.netCashCents⟩

def ownerCharge (x : FATCAPayment) : Option OffshoreCharge := do
  let v := x.holder
  let total := x.income.amountSubjectDollars
  let agreement := foreignBank v && foreignAccountAgreement v
  let delegated := x.allocatedToNoncompliance.isSome
  let allocated := x.allocatedToNoncompliance.getD 0
  guard (x.idAndPaymentTranchesEstablished && x.agentControlsFunds &&
    v.groupVoteAndValueBP ≤ 10000 && allocated ≤ total &&
    v.owners.all (fun s => s.voteOrProfitsBP ≤ 10000 && s.valueCapitalOrBeneficialBP ≤ 10000) &&
    x.income.confirmedTreatyMaximumBP.all (·≤3000) &&
    x.passthruExposedAllocated ≤ x.passthruGross &&
    (!delegated || (agreement && x.agentNotifiedAndTreatyWaived)) &&
    (x.income.payee != .nonresidentIndividual || !v.foreignEntity))
  let tranche := fun amount status =>
    Withheld.twoChapters ⟨{x.income with amountSubjectDollars := amount},fatcaCovered x,status,true⟩
  let t := assembleWithholding (tranche allocated (.ffi false)) (tranche (total-allocated) (institutionClass v))
  let chapter4 := t.chapterFourCents
  guard (x.actualChapterFourCents ≤ chapter4 && x.remittedCents ≤ x.actualChapterFourCents &&
    x.primaFacieOverpaymentCents ≤ x.actualChapterFourCents)
  let ffiOwner := foreignBank v && !delegated && x.actualChapterFourCents>0
  let cap := x.income.confirmedTreatyMaximumBP.map (fun bp =>
    x.actualChapterFourCents-Withheld.cents total bp)
  let refund := Withheld.ownerRefund
    ⟨x.primaFacieOverpaymentCents,x.informationSuppliedForRefund,ffiOwner,cap⟩
  let passthru := agreement && !delegated && x.kind != .foreignPassthruOnly
  let acc := x.account
  let report := agreement && accountReported acc
  let close := report && acc.foreignLawPreventsReport && !acc.waiverReceived && acc.reasonablePeriodExpired
  return ⟨t,if passthru then Withheld.cents x.passthruExposedAllocated 3000 else 0,
    chapter4-x.remittedCents,if delegated then 0 else refund,ffiOwner,
    (substantialOwners v).length,report,close⟩

def foreignInstitutionRows (x : FATCAPayment) : TradeRows :=
  let o := ownerCharge x
  let ok := o.isSome
  let v := x.holder
  let bank := foreignBank v
  let source := ok && bank && fatcaCovered x
  let comply := bank && foreignAccountAgreement v
  let deemed := bank && coveredWithoutAgreement v
  let procedure := deemed && v.noUSAccountsPrescribedProcedures && v.additionalDeemedRequirementsMet
  let delegate := source && x.allocatedToNoncompliance.isSome
  let fourth := (o.map (·.withheld.chapterFourCents)).getD 0
  let flow := (o.map (·.furtherPassthru)).getD 0
  let a := x.account
  let report := o.any (·.reportAccount)
  let alt := report && a.alternativeReportingElection
  let info := report && !alt
  let bar := report && a.foreignLawPreventsReport
  let ordinary := a.category == .deposit
  let group := v.groupVoteAndValueBP>5000 || v.otherMemberControl954
  let exc := reliableOwner v && protectedFFI v.beneficialOwnerProtection
  let protect := fun k => traceIf (exc && v.beneficialOwnerProtection == k) "Protected beneficial owner"
  [[ratioIf source fourth 100,checkIf (!ok) "Verify ownership, status, allocations and withholding evidence"],
   [traceIf comply "Effective agreement"],[traceIf comply "Identify each holder"],
   [traceIf comply "Verify accounts and perform due diligence"],[traceIf report "Annual account report"],
   [ratioIf comply flow 100],[valueIf (comply && !delegate) x.passthruExposedAllocated],
   [ratioIf (comply && !delegate) flow 100],[traceIf report "Supply additional information on request"],
   [traceIf bar "Foreign-law bar"],[traceIf bar "Seek effective waiver from all holders"],
   [traceIf (o.any (·.closeAccount)) "Close after reasonable time without waiver"],
   [traceIf v.terminated "Secretary terminated agreement for noncompliance"],
   [traceIf deemed "Deemed compliant"],[traceIf procedure "Procedural qualification"],
   [traceIf procedure "No US accounts under prescribed procedures"],
   [traceIf procedure "Special other-institution account requirements"],
   [traceIf (deemed && v.exemptComplianceClassOrIGA) "Covered institution class or IGA"],
   [traceIf delegate "Election for upstream withholding"],
   [valueIf delegate flow],[valueIf delegate (x.allocatedToNoncompliance.getD 0)],
   [traceIf delegate "Agreement incorporates delegation"],
   [traceIf delegate "Notify agent of election and allocation"],[traceIf delegate "Waive treaty right on withheld portion"],
   [traceIf delegate "Election for authorized class of payments"],
   [traceIf report "Annual information"],[traceIf report "Obtain holder or owner name, address and TIN"],
   [traceIf report "Obtain account number"],[traceIf info "Report value under prescribed method"],
   [traceIf info "Gross receipts, withdrawals and payments subject to exceptions"],
   [traceIf alt "Alternative reporting election"],[traceIf alt "Omit ordinary balance and flows requirement"],
   [traceIf alt "Apply §§6041,6042,6045,6049"],[traceIf alt "Treat institution as US"],
   [traceIf alt "Treat covered holder as individual US citizen"],[traceIf alt "Observe election conditions"],
   [traceIf (comply && a.qualifiedIntermediary) "Additional to QI duties"],
   [traceIf bank "Institution definitions"],[traceIf (accountReported a) "US account"],
   [traceIf (exemptSmallDeposit a) "Exclude small individual depository account"],
   [traceIf (ordinary && a.allNaturalPersons) "All holders natural"],
   [valueIf ordinary a.maxAggregatedDepositBalance],[traceIf (ordinary && group) "Aggregate affiliated accounts as prescribed"],
   [traceIf (a.heldByQualifiedInstitution || a.equivalentReporting) "Avoid duplicate report"],
   [traceIf a.heldByQualifiedInstitution "Other compliant institution"],[traceIf a.equivalentReporting "Equivalent reports"],
   [traceIf (a.category != .excluded) "Financial account"],[traceIf ordinary "Deposit"],
   [traceIf (a.category == .custody) "Custody"],
   [traceIf (a.category == .nontradedInterest) "Eligible equity or debt"],
   [traceIf (a.category == .nontradedInterest) "Maintained by issuing institution"],
   [traceIf a.usOwnedForeignHolder "Foreign entity with substantial US owner"],
   [traceIf bank "Foreign FI outside possession exception"],[traceIf (isFinancial v) "Financial institution"],
   [traceIf v.depositInstitution "Deposits"],[traceIf v.substantialCustody "Substantial custody for others"],
   [traceIf v.investment1471d5c "Investment entity"],
   [traceIf (recalcitrantFatca a) "Recalcitrant account holder"],
   [traceIf a.ignoredReasonableRequest "Failed information request"],[traceIf (refusedWaiver a) "Waiver refused"],
   [valueIf comply x.passthruGross],[traceIf comply "Agreement and reports"],
   [traceIf report "Own accounts"],[traceIf (comply && group) "Other group members subject to exceptions"],
   [traceIf group "Expanded group"],[ratioIf group v.groupVoteAndValueBP 10000],
   [traceIf group "Ignore §1504(b)(2) and (3)"],[traceIf v.otherMemberControl954 "Controlled noncorporate member"],
   [traceIf exc "Protected beneficial owner"],[protect .government],[protect .international],
   [protect .centralBank],[protect .lowRisk]]

def nonfinancialEntityRows (x : FATCAPayment) : TradeRows :=
  let v := x.holder
  let nffe := nonfinancialForeign v
  let o := ownerCharge x
  let on := o.isSome && nffe && fatcaCovered x
  let excepted := nffe && qualifyingNffeEvidence v
  let clean := reliableOwner v
  let empty := clean && v.certifiedNoOwners && (substantialOwners v).isEmpty
  let listed := clean && certifiedOwners v && !v.certifiedNoOwners
  let protect := fun k => traceIf (excepted && v.beneficialOwnerProtection == k) "Beneficial owner exception"
  [[traceIf on "Withholdable payment to NFFE"],[traceIf nffe "Beneficial owner NFFE"],
   [traceIf (on && Withheld.failCompliance (institutionClass v)) "Insufficient certification or report"],
   [ratioIf on ((o.map (·.withheld.chapterFourCents)).getD 0) 100],
   [traceIf (nffe && (empty || listed)) "Requirements met"],[traceIf (empty || listed) "Information obtained"],
   [traceIf empty "Certified no substantial US owners"],[countIf listed (substantialOwners v).length],
   [traceIf clean "No reason to doubt"],[traceIf (listed && v.agentReportedToIRS) "Agent reported owners"],
   [traceIf (excepted || v.lowRiskPaymentNFFE) "No §1472 levy"],
   [traceIf excepted "Eligible beneficial owner"],[protect .listed],[protect .listedGroup],[protect .possessionOwned],
   [protect .government],[protect .international],[protect .centralBank],
   [protect .otherNFFE,protect .lowRisk,traceIf (excepted && v.nffeRatios.any activeNFFE) "Active NFFE"],
   [traceIf v.lowRiskPaymentNFFE "Designated low-risk payment"],[traceIf nffe "Nonfinancial foreign entity"]]

def foreignAgentRows (x : FATCAPayment) : TradeRows :=
  let o := ownerCharge x
  let ok := o.isSome
  let refund := (o.map (·.refund)).getD 0
  let special := o.any (·.refundNoInterest)
  let treaty := x.income.confirmedTreatyMaximumBP.isSome
  [[ratioIf ok ((o.map (·.agentDue)).getD 0) 100,traceIf ok "Agent liable and indemnified for compliant payment"],
   [ratioIf ok refund 100],[traceIf special "Proper §1471 tax from specified FI payment"],
   [ratioIf (special && treaty) (x.income.confirmedTreatyMaximumBP.getD 0) 10000],
   [ratioIf (special && treaty) refund 100],[traceIf (special && treaty) "No interest"],
   [valueIf (special && !treaty) 0],[traceIf special "FFI beneficial owner"],
   [valueIf (ok && !x.informationSuppliedForRefund) 0],
   [traceIf ok "§3406(f) information-use restrictions"],
   [traceIf (foreignBank x.holder && (foreignAccountAgreement x.holder || coveredWithoutAgreement x.holder))
     "Compliant institution identity excluded from §6103 return information"],
   [ratioIf ok ((o.map (·.withheld.additionalChapterThreeCents)).getD 0) 100],
   [ratioIf ok ((o.map (·.furtherPassthru)).getD 0) 100],
   [checkIf (!ok) "Verify documentation, special exemptions and permitted coordination"]]

def chapterFourPayment (k : String) (q : FATCAPayment) : Option (Resolution OffshoreCharge) := do
  guard (["US:1471","US:1472","US:1473","US:1474"].contains k)
  let r ← ownerCharge q
  return .onlyWhen true r r

theorem chapterFourPayment_exact (k : String) (q : FATCAPayment) (r : OffshoreCharge) :
    resolve (chapterFourPayment k) q = some r ↔ permits (chapterFourPayment k) q r :=
  prescribed_effect _ _ _

def paidInstitution (complies : Bool) : FATCAPayment :=
  let withheld := if complies then 0 else 360000
  {income := (Withheld.bankDividend complies).pay,kind := .usFDAP,agentControlsFunds := true,
   holder := {
     foreignEntity := true,depositInstitution := true,entity := .corporation,
     owners := [],beneficialOwnerProtection := .ordinary,statusEvidenceAccepted := true,agreement := complies},
   account := smallAccount 50001,actualChapterFourCents := withheld,remittedCents := withheld,
   primaFacieOverpaymentCents := withheld,informationSuppliedForRefund := true,idAndPaymentTranchesEstablished := true}

def privateDividend (bp : Nat) : FATCAPayment :=
  let x := paidInstitution true
  let holder := {x.holder with
    depositInstitution := false,agreement := false,owners := [⟨.specified,bp,0,false,false⟩],
    certifiedNoOwners := true}
  {x with holder}

def delegatedPortion : FATCAPayment :=
  {(paidInstitution true) with allocatedToNoncompliance := some 4000,agentNotifiedAndTreatyWaived := true}

theorem one_payment_no_double_withholding :
    (ownerCharge (paidInstitution false)).map (·.withheld) =
      (Withheld.atSource (Withheld.bankDividend false)).toOption ∧
    (ownerCharge delegatedPortion).map (fun s => (s.withheld.totalCents,s.agentDue)) = some (240000,120000) ∧
    (ownerCharge (privateDividend 1000)).map (·.withheld.chapterFourCents) = some 0 ∧
    (ownerCharge (privateDividend 1001)).map (·.withheld.chapterFourCents) = some 360000 :=
  by decide +kernel

theorem treaty_refund_needs_identification :
    (ownerCharge (paidInstitution false)).map (·.refund) = some 180000 ∧
    (ownerCharge {(paidInstitution false) with informationSuppliedForRefund := false}).map (·.refund) = some 0 :=
  by decide +kernel

inductive ForeignPayeeRead where
  | institution (facts : FATCAPayment)
  | otherEntity (facts : FATCAPayment)
  | beneficial (facts : FATCAPayment)
  | agent (facts : FATCAPayment)
  deriving Repr, ToJson, FromJson

def fatcaIncomePlan : ForeignPayeeRead → Plan TradeEffect
  | .institution x => ⟨"US:1471",foreignInstitutionRows x⟩
  | .otherEntity x => ⟨"US:1472",nonfinancialEntityRows x⟩
  | .beneficial x => ⟨"US:1473",ownerStatusRows x⟩
  | .agent x => ⟨"US:1474",foreignAgentRows x⟩

abbrev fatcaIncomeRule := readPlan fatcaIncomePlan
theorem fatcaIncome_cases (k : String) (x : ForeignPayeeRead) (v : Judgments TradeEffect) :
    resolve (fatcaIncomeRule k) x = some v ↔ permits (fatcaIncomeRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
