import TaxLaw.DisclosureApplicants
import TaxLaw.FranchisePaymentPlans
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

inductive ApprovalVote where
  | approved | rejected (against membership : Nat)
  deriving Repr, ToJson, FromJson
structure DisclosureDecision where
  received : Date
  executiveAndChiefCounselSubmitted : Option Date
  maintainsAnonymity : Bool
  action : Option (Date × ApprovalVote)
  asOf : Date
  deriving Repr, ToJson, FromJson
def validSubmission (p : DisclosureDecision) : Option Date :=
  p.executiveAndChiefCounselSubmitted.filter (fun d => p.maintainsAnonymity && withinProgram p.received p.asOf d)
def decisionBy (p : DisclosureDecision) := (validSubmission p).map (plusDays 45)
def timelyBoardVote (p : DisclosureDecision) : Option Bool := do
  let start ← validSubmission p
  let (atDay,vote) ← p.action
  guard (withinProgram start (plusDays 45 start) atDay && atDay.stamp ≤ p.asOf.stamp)
  match vote with
  | .approved => return true
  | .rejected against membership =>
    guard (against ≤ membership && 2*against > membership)
    return false
def deemedApproved (p : DisclosureDecision) :=
  (timelyBoardVote p).isNone && (decisionBy p).any (fun d => d.stamp < p.asOf.stamp)
def boardApprovedVDA (p : DisclosureDecision) := timelyBoardVote p == some true || deemedApproved p

structure DisclosureYear where
  yearEnd : Date
  extendedReturnDue : Date
  requiredEntityReturn : Bool
  allEntityReturnsFiled : Option Date
  entityTaxImposed : Nat
  entityTaxShown : Nat
  correctedTotalOnQualifiedAmendment : Option Nat
  ftbAcceptsGoodFaith : Bool
  deriving Repr, ToJson, FromJson
def disclosureUnderstated (y : DisclosureYear) :=
  y.requiredEntityReturn && y.allEntityReturnsFiled.isSome && Disputes.lowTax
    ⟨y.entityTaxImposed,y.correctedTotalOnQualifiedAmendment.getD y.entityTaxShown,y.ftbAcceptsGoodFaith⟩
inductive ComplianceFailure where
  | materialMisrepresentation | omittedFiling | payment | installments | understatement | prospective
  deriving Repr, ToJson, FromJson, DecidableEq
inductive WaiverCategory where
  | failure19131 | payment19132 | estimate19136 | code6810or8810a | foreign19141_5 | corporationEstimate19142
  | partnership19172 | subchapterS19172_5 | informationReturns19183 | contract23305_1 | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure DisclosureAccount where
  profile : ApplicantProfile
  decision : DisclosureDecision
  -- Covered years designated in the written agreement. May include short years.
  priorSixYears : List DisclosureYear
  grantedFullExtension : Bool
  allTermsAgreed : Bool
  boardWaivedForQueriedItem : List WaiverCategory
  estimatedInstallmentDue : Option Date
  entityMisrepresentedMaterialFacts : Bool
  entityTotalPayableAfterWaivers : Nat
  entityPayoff : Option Date
  entityPaymentPlan : Option InstallmentAccount
  planContainsInterest : Bool
  installments : List (Date × Option Date)
  otherPlanBreach : Bool
  entityFailedToBeginProspectiveCompliance : Bool
  findings : List ComplianceFailure
  deriving Repr, ToJson, FromJson
def vdSigning (p : DisclosureAccount) := p.profile.signedByAuthorizedFTBPerson.getD p.profile.entered
def executedDisclosure (p : DisclosureAccount) :=
  let a := p.profile
  let d := p.decision
  modernAgreement a && eligibleApplicant a && boardApprovedVDA d && p.allTermsAgreed &&
    withinProgram d.received d.asOf a.entered &&
    a.signedByAuthorizedFTBPerson.any (withinProgram d.received d.asOf)
def vdYearsValid (p : DisclosureAccount) :=
  p.priorSixYears.length ≤ 6 && (p.priorSixYears.map (·.yearEnd)).eraseDups.length == p.priorSixYears.length &&
    p.priorSixYears.all (fun y => y.yearEnd.valid && y.extendedReturnDue.valid && y.yearEnd.stamp < (vdSigning p).stamp)
def vdExtendedBy (p : DisclosureAccount) :=
  p.priorSixYears.foldl (fun last y => Remedy.laterDate last y.extendedReturnDue) (plusDays 120 (vdSigning p))
def disclosureDue (p : DisclosureAccount) :=
  if p.grantedFullExtension then vdExtendedBy p else plusDays 30 (vdSigning p)
def applicableEntityPlan (p : DisclosureAccount) :=
  p.entityPaymentPlan.filter (fun x => validPlanDates x && x.today == p.decision.asOf &&
    x.proposal.onDate.stamp ≤ (disclosureDue p).stamp)
def hasDisclosureInstallments (p : DisclosureAccount) :=
  (applicableEntityPlan p).any (fun x => p.planContainsInterest && exercisedBy x.today x.agreed)
-- Only 19008(d)(1) and (2) apply here. Termination of an accepted plan
-- does not start a new statutory rejection period.
def entityPayBy (p : DisclosureAccount) : Option Date := do
  let nominal := disclosureDue p
  let some x := applicableEntityPlan p | return nominal
  if let some rejected := x.rejected then
    let last := Remedy.laterDate nominal (plusDays 30 rejected)
    if (timelyPlanReview x).isSome then
      return Remedy.laterDate last (← x.reviewResolved)
    return last
  let finish ← x.offerWithdrawn <|> x.agreed
  return Remedy.laterDate nominal finish
def missedAfter (asOf last : Date) (completed : Option Date) :=
  last.valid && asOf.valid && last.stamp < asOf.stamp && !paidByDate last completed
def disclosureDefect (p : DisclosureAccount) (f : ComplianceFailure) : Bool :=
  let today := p.decision.asOf
  match f with
  | .materialMisrepresentation => p.entityMisrepresentedMaterialFacts
  | .omittedFiling => p.priorSixYears.any (fun y =>
      y.requiredEntityReturn && missedAfter today (disclosureDue p) y.allEntityReturnsFiled)
  | .payment => p.entityTotalPayableAfterWaivers > 0 && !hasDisclosureInstallments p &&
      (entityPayBy p).any (fun d => missedAfter today d p.entityPayoff)
  | .installments => hasDisclosureInstallments p &&
      (p.otherPlanBreach || p.installments.any (fun (d,pay) =>
        !paidByDate d p.entityPayoff && missedAfter today d pay))
  | .understatement => p.priorSixYears.any (fun y => paidByDate today y.allEntityReturnsFiled && disclosureUnderstated y)
  | .prospective => p.entityFailedToBeginProspectiveCompliance
def disclosureVoided (p : DisclosureAccount) :=
  p.profile.entered.valid && p.profile.entered.year ≥ 2011 &&
    exercisedBy p.decision.asOf p.profile.signedByAuthorizedFTBPerson && p.findings.any (disclosureDefect p)
def bindingDisclosure (p : DisclosureAccount) :=
  executedDisclosure p && !disclosureVoided p
def nullityRows (src : String) (p : DisclosureAccount) : Plan Effect :=
  let applies := p.profile.entered.valid && p.profile.entered.year ≥ 2011
  let voided := disclosureVoided p
  let found := fun k => voided && p.findings.contains k && disclosureDefect p k
  let plan := applies && (applicableEntityPlan p).isSome
  let last := entityPayBy p
  let row := directRow
  ⟨src,[
    row voided "Agreement null and void upon FTB finding." ++
      [clause (!vdYearsValid p || (p.entityPaymentPlan.isSome && (applicableEntityPlan p).isNone)) False
         (.review "Verify covered years, installment application and all relevant dates.")],
    row (found .materialMisrepresentation) "Material fact misrepresented in applying or entering.",
    row (found .omittedFiling) "Entity failed required filing under agreement.",
    row (found .payment || found .installments) "Full payment or installment breach.",
    row applies "FTB may arrange installments with interest in lieu of full payment." ++ row (found .installments) "Installment terms breached.",
    row plan "Protect the offer, rejection and timely pending review periods of section 19008(d)(1) and (2)." ++
      [clause (plan && !hasDisclosureInstallments p && last.isSome) False (.deadline (last.getD (disclosureDue p)))],
    row (found .understatement) "At least 10 percent understated in a covered year after any qualified amendment, without accepted good faith.",
    row (found .prospective) "Entity failed to begin compliance prospectively.",
    row voided "Assessment limit and waivers cease to bind FTB." ++
      [clause voided False (.review "Check historical cross-reference to section 19191(h).")],
    row applies "Applies to agreements entered beginning January 1, 2011."]⟩
def warehouseApproval : DisclosureDecision :=
  ⟨⟨2026,1,10⟩,some ⟨2026,3,1⟩,true,none,⟨2026,6,1⟩⟩
def priorDisclosureYear (n : Nat) : DisclosureYear :=
  ⟨⟨n,12,31⟩,⟨n+1,10,15⟩,true,some ⟨2026,5,19⟩,100000,90000,some 90001,false⟩
def warehouseDisclosure : DisclosureAccount :=
  ⟨{warehouseMember with role := .entity},warehouseApproval,[2020,2021,2022,2023,2024,2025].map priorDisclosureYear,
    false,true,[.informationReturns19183],some ⟨2026,4,15⟩,false,600000,some ⟨2026,5,20⟩,none,false,[],false,false,[]⟩
def defectiveVDA := {warehouseDisclosure with
  priorSixYears := {priorDisclosureYear 2020 with correctedTotalOnQualifiedAmendment := none} :: warehouseDisclosure.priorSixYears.tail,
  findings := [.understatement]}
def reviewedVDAInstallments : DisclosureAccount :=
  let request : PaymentProposal :=
    ⟨⟨2026,5,15⟩,"11",false,false,600000,0,false,true,some true,true,[],some 12,true⟩
  let today : Date := ⟨2026,7,21⟩
  let plan : InstallmentAccount :=
    ⟨today,request,none,some ⟨2026,6,1⟩,none,none,some ⟨2026,7,1⟩,none,600000,600000,
      none,none,none,false,false,none,none,none⟩
  {warehouseDisclosure with
    decision := {warehouseApproval with asOf := today}, entityPaymentPlan := some plan,
    findings := [.payment], entityPayoff := none}
theorem review_protects_vda_full_payment_window :
    let q := reviewedVDAInstallments
    let late := q.entityPaymentPlan.map (fun a => {a with reviewFiled := some ⟨2026,7,2⟩})
    (entityPayBy q).isNone ∧ !disclosureVoided q ∧
      disclosureVoided {q with entityPaymentPlan := late} := by decide +kernel
theorem majority_and_expiry_of_review :
    let vote := fun n => {warehouseApproval with action := some (⟨2026,4,15⟩,.rejected n 3)}
    !deemedApproved {warehouseApproval with asOf := ⟨2026,4,15⟩} ∧
    deemedApproved {warehouseApproval with asOf := ⟨2026,4,16⟩} ∧
    !boardApprovedVDA (vote 2) ∧ boardApprovedVDA (vote 1) := by decide +kernel
theorem ten_percent_and_qualified_amendment :
    bindingDisclosure warehouseDisclosure ∧ disclosureVoided defectiveVDA ∧
    !disclosureVoided {defectiveVDA with findings := []} ∧
    !disclosureUnderstated {priorDisclosureYear 2020 with correctedTotalOnQualifiedAmendment := none, ftbAcceptsGoodFaith := true} :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
