import TaxLaw.RefundsOnLaterPayments
import TaxLaw.ExciseNoticeDelivery
import TaxLaw.ServiceExpiry
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure DeficiencyCause where
  partlyNegligent : Bool
  intentionalDisregard : Bool
  partlyFraudulent : Bool
  intentToEvadeTax : Bool
  intentToEvadeAuthorizedRules : Bool
  willfulOrKnowing : Bool
  incorrectInformationGiven : Bool
  informationWithheld : Bool
  causedPaymentDeficit : Bool
  departmentMadeFinding : Bool
  preponderance : Bool
  deriving Repr, ToJson, FromJson
def fraudGround (taxOnly : Bool) (x : DeficiencyCause) :=
  x.partlyFraudulent || x.intentToEvadeTax || (!taxOnly && x.intentToEvadeAuthorizedRules)
def informationGround (afterSB166 : Bool) (x : DeficiencyCause) :=
  x.willfulOrKnowing && (x.incorrectInformationGiven || x.informationWithheld) &&
     x.causedPaymentDeficit && x.departmentMadeFinding && (!afterSB166 || x.preponderance)
def generatingOrHandlingFee (hsc : String) (due : Date) :=
  ["25205.5","25205.5.2"].contains hsc && due.valid && due.stamp ≥ 20241130
def beforeAssessmentChange (d : Date) :=
  d.valid && d.stamp ≥ 20250101 && d.stamp < 20260706
-- CDTFA's §43201.01 history records the 2025 deletion and 2026
-- reinsertion of the express preponderance requirement.
def handlingPenalty (basisCents : Nat) (hsc : String) (due decision : Date)
    (cause : DeficiencyCause) : Option Nat := do
  guard (generatingOrHandlingFee hsc due && decision.valid && decision.stamp ≥ 20250101)
  return if informationGround (!beforeAssessmentChange decision) cause then 3*basisCents else 0

structure ReciprocalNotice where
  proposedSalesTax : Bool
  previousNoticeSalesTax : Bool
  otherDeterminationServedUnder : Option String
  sameProperty : Bool
  deriving Repr, ToJson, FromJson
def reciprocalSalesUse (q : ReciprocalNotice) :=
  q.sameProperty && q.proposedSalesTax != q.previousNoticeSalesTax &&
    q.otherDeterminationServedUnder.any ["6487(a)","6487(b)","6486","6515","6536"].contains

structure AlternativeSiteCharge where
  proposed : HazardFee
  other : HazardFee
  sameSite : Bool
  samePeriod : Bool
  otherPaid : Bool
  otherNoticeGivenUnder : Option String
  departmentFinalOnOther : Option Date
  courtFinalOnOther : Option Date
  deriving Repr, ToJson, FromJson
def siteTaxAlternative (legacy : Bool) (p : AlternativeSiteCharge) :=
  let disposal (fee : HazardFee) := fee == .hsc25205x25c || (legacy && fee == .hsc25205x25b)
  p.sameSite && p.samePeriod && (p.otherPaid || p.otherNoticeGivenUnder.any ["43201","43350"].contains) &&
    ((disposal p.proposed && p.other == .hsc25205x2) || (p.proposed == .hsc25205x2 && disposal p.other))
def relatedFinal (p : AlternativeSiteCharge) : Option Date := do
  guard (p.departmentFinalOnOther.all Date.valid && p.courtFinalOnOther.all Date.valid)
  let d ← p.departmentFinalOnOther <|> p.courtFinalOnOther
  return Procedure.later d p.courtFinalOnOther
def specialServiceLimit (p : AlternativeSiteCharge) :=
  (relatedFinal p).map (California.Statute.plusDays 90)

structure LimitationFacts where
  periodEnding : Date
  statutoryDue : Date
  filed : Option Date
  annual : Bool
  returnUnder6452x1 : Bool
  cause : DeficiencyCause
  hazardousChargeUnder : String
  alternative : Option AlternativeSiteCharge
  reciprocal : Option ReciprocalNotice
  deriving Repr, ToJson, FromJson
def schemeMode (basis : String) : ExciseAssessment.Basis :=
  match basis with
  | "30207" | "46203" => .twentyFifth
  | "38417" | "40077" | "8782" | "6487" => .month
  | "60315" | "7675" => .monthReturn
  | "41076" => .second
  | _ => .due
def endsForNotice (basis : String) (q : LimitationFacts) :=
  if ["38417","40077"].contains basis || (basis == "6487" && !q.annual)
     then Procedure.quarterEnd q.periodEnding else q.periodEnding
def unboundedConduct (basis : String) (legacy : Bool) (q : LimitationFacts) :=
  if basis == "43202" && !legacy && generatingOrHandlingFee q.hazardousChargeUnder q.statutoryDue then
     informationGround true q.cause
  else fraudGround (basis == "30207" || basis == "8782") q.cause

inductive AssessmentLimit where
  | through (last : Date) | misconduct | reciprocal | qualifiedUse | incomplete
  deriving Repr, DecidableEq
def siteLiability (basis : String) (legacy : Bool) (q : LimitationFacts) : Option AlternativeSiteCharge :=
  if basis == "43202" then q.alternative.filter (siteTaxAlternative legacy) else none
def serviceLimit (basis : String) (legacy : Bool) (q : LimitationFacts) : AssessmentLimit :=
  let alternate := siteLiability basis legacy q
  if alternate.isSome then
    ((alternate.bind specialServiceLimit).map AssessmentLimit.through).getD .incomplete
  else if basis == "6487" && q.returnUnder6452x1 then .qualifiedUse
  else if basis == "6487" && q.reciprocal.any reciprocalSalesUse then .reciprocal
  else if !q.periodEnding.valid || !q.statutoryDue.valid || !q.filed.all Date.valid then .incomplete
  else
    let s : ExciseAssessment.ServedOn :=
      ⟨endsForNotice basis q,q.statutoryDue,q.filed,unboundedConduct basis legacy q,q.statutoryDue⟩
    ((ExciseAssessment.serveThrough (schemeMode basis) s).map AssessmentLimit.through).getD .misconduct
-- The applicable amendment date concerns the action. For historical
-- cases the text of §43202 is also implemented as it stood in 2025.
def applicableServiceLimit (basis : String) (q : LimitationFacts) (action : Date) :=
  if !action.valid || (basis == "43202" && action.stamp < 20250101) then AssessmentLimit.incomplete
  else serviceLimit basis (beforeAssessmentChange action) q
def factualMistake : DeficiencyCause :=
  ⟨false,false,false,false,false,true,true,false,true,true,false⟩
def ordinaryLimitFacts : LimitationFacts :=
  ⟨⟨2022,3,31⟩,⟨2022,4,18⟩,some ⟨2022,4,14⟩,false,false,factualMistake,"",none,none⟩
def pairedGeneration : AlternativeSiteCharge :=
  ⟨.hsc25205x2,.hsc25205x25b,true,true,false,some "43350",some ⟨2026,3,1⟩,some ⟨2026,4,1⟩⟩
theorem same_site_and_evidence_amendment :
    let q := {ordinaryLimitFacts with alternative := some pairedGeneration}
    applicableServiceLimit "43202" q ⟨2026,7,5⟩ = .through ⟨2026,6,30⟩ ∧
    applicableServiceLimit "43202" q ⟨2026,7,6⟩ = .through ⟨2025,4,18⟩ ∧
    handlingPenalty 7500 "25205.5" ⟨2024,11,29⟩ ⟨2025,2,1⟩ factualMistake = none ∧
    handlingPenalty 7500 "25205.5" ⟨2024,11,30⟩ ⟨2026,7,5⟩ factualMistake = some 22500 ∧
    handlingPenalty 7500 "25205.5" ⟨2024,11,30⟩ ⟨2026,7,6⟩ factualMistake = some 0 := by decide +kernel
theorem no_return_or_late_return :
    serviceLimit "46203" false ordinaryLimitFacts = .through ⟨2025,4,25⟩ ∧
    serviceLimit "46203" false {ordinaryLimitFacts with filed := none} = .through ⟨2030,4,18⟩ ∧
    serviceLimit "41076" false {ordinaryLimitFacts with filed := none} = .through ⟨2030,5,31⟩ ∧
    serviceLimit "40077" false {ordinaryLimitFacts with filed := some ⟨2022,7,19⟩} = .through ⟨2025,7,19⟩ :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
