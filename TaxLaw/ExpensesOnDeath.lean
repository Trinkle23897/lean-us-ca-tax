import TaxLaw.ExemptionComponents
import TaxLaw.EstateWorksheet

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)
open Succession (Claim)

inductive EstateCharge
  | funeral | administration | demand | debt | otherAdministration
  | newIncomeTaxPropertyOrDeathTax | remainderman2044 | extensionInterest6166
  deriving Repr, DecidableEq, ToJson, FromJson

structure ChargeAmount where
  purpose : EstateCharge
  facts : Claim
  allowedLocally : Bool
  necessaryAdministrationWithinAssessmentPeriod : Bool
  securedInterestIncludedGross : Bool
  deriving Repr, ToJson, FromJson

def ChargeAmount.net (x : ChargeAmount) :=
  if !x.allowedLocally then 0 else match x.purpose with
  | .newIncomeTaxPropertyOrDeathTax | .remainderman2044 | .extensionInterest6166 => 0
  | .otherAdministration => if x.necessaryAdministrationWithinAssessmentPeriod then Succession.validAmount x.facts else 0
  | .debt => if x.securedInterestIncludedGross then Succession.validAmount x.facts else 0
  | _ => Succession.validAmount x.facts

structure LiabilityAtDeath where
  charges : List ChargeAmount
  subjectValueAfterLosses : Nat
  qualifyingPaymentsInExcessBeforeFilingDate : Nat
  foreignTaxOnIncludedLocatedCharitableProperty : Nat := 0
  timelyElectionForCitizenOrResident : Bool := false
  reductionBenefitsOnlyQualifyingCharitableTransferees : Bool := false
  deriving Repr, ToJson, FromJson

namespace LiabilityAtDeath
def sum (x : LiabilityAtDeath) (k : EstateCharge) :=
  ((x.charges.filter (fun c=>c.purpose==k)).map (·.net)).sum
def allowance (x : LiabilityAtDeath) : Succession.Expense :=
  let claim := fun k => Claim.mk (x.sum k) false false false 0
  ⟨x.sum .funeral+x.sum .administration,[claim .demand,claim .debt],x.subjectValueAfterLosses,
   x.qualifyingPaymentsInExcessBeforeFilingDate,x.sum .otherAdministration⟩
def elective (x : LiabilityAtDeath) := x.timelyElectionForCitizenOrResident && x.reductionBenefitsOnlyQualifyingCharitableTransferees
def foreign (x : LiabilityAtDeath) := if x.elective then x.foreignTaxOnIncludedLocatedCharitableProperty else 0
def total (x : LiabilityAtDeath) := Succession.deductibleClaim x.allowance+x.foreign
def lines (x : LiabilityAtDeath) :=
  let b := baseLine true
  let n := fun k=>b (x.sum k)
  let promised := x.charges.filter (fun c=>c.facts.obligationByPromise)
  [b x.total,n .funeral,n .administration,n .demand,n .debt,metTest (x.charges.all (·.allowedLocally)),
   n .otherAdministration,b (promised.map (·.net)).sum,n .newIncomeTaxPropertyOrDeathTax,n .remainderman2044,
   n .extensionInterest6166,b (x.subjectValueAfterLosses+x.qualifyingPaymentsInExcessBeforeFilingDate),
   b x.foreign,metTest x.reductionBenefitsOnlyQualifyingCharitableTransferees,
   taxLine x.elective "Waive death tax convention credit to the extent deducted.",
   numbers x.elective 2014,numbers (promised.any (fun c=>c.facts.bonaFideFullPriceOr2516spouse)) 2043]
end LiabilityAtDeath

structure StateTaxesAtDeath where
  filed : Date
  paid : Date
  claimed : Date
  qualifyingTaxOnCurrentDecedent : Nat
  petitionDecisionFinal : Option Date := none
  paymentExtendedThrough : Option Date := none
  timelyRefundClaim : Bool := false
  mailedDisallowance : Option Date := none
  refundCourtDecisionFinal : Option Date := none
  waiverFiled : Option Date := none
  deriving Repr, ToJson, FromJson

namespace StateTaxesAtDeath
def endDate (x : StateTaxesAtDeath) : Option Date := do
  let events := x.petitionDecisionFinal.toList ++ (if x.timelyRefundClaim then x.mailedDisallowance.toList++x.refundCourtDecisionFinal.toList else [])
  let w := if x.timelyRefundClaim then x.waiverFiled else none
  guard (([x.filed,x.paid,x.claimed]++events++w.toList++x.paymentExtendedThrough.toList).all (·.valid))
  return Succession.extraTime x.filed events x.paymentExtendedThrough w

-- A date does not specify time of expiration. A payment or claim on
-- the boundary requires the deadline and mailing rules to be resolved.
def deduction (x : StateTaxesAtDeath) : Option Nat := do
  let d ← x.endDate
  guard (max x.paid.stamp x.claimed.stamp != d.stamp)
  return Succession.paidState d x.paid x.claimed x.qualifyingTaxOnCurrentDecedent

def lines (x : StateTaxesAtDeath) :=
  let day := fun (v : Option Date) => quarterDate v.isSome (v.getD x.filed)
  let plus := fun (v : Option Date)=>day (v.map fun d=>California.Statute.plusDays 60 d)
  let r := x.timelyRefundClaim
  [knownDollars x.deduction ++ missingEstimate x.deduction.isNone "Determine final payment and filing deadline.",
   day x.endDate,quarterDate x.filed.valid (ISO.afterMonths x.filed 48),
   metTest (x.petitionDecisionFinal.isSome || x.paymentExtendedThrough.isSome || r),
   plus x.petitionDecisionFinal,day x.paymentExtendedThrough,metTest r,
   plus (if r then x.mailedDisallowance else none),plus (if r then x.refundCourtDecisionFinal else none),
   day (if r then x.waiverFiled.map (fun d=>ISO.afterMonths d 24) else none),
   taxLine (x.deduction.any (·>0)) "Refund within the special period without interest."]
end StateTaxesAtDeath

def disallowedClaim : LiabilityAtDeath :=
  {charges:=[⟨.demand,⟨45000,false,true,false,7000⟩,true,false,false⟩,
    ⟨.debt,⟨100000,false,false,false,0⟩,true,false,true⟩,⟨.remainderman2044,⟨55000,false,false,true,0⟩,true,false,true⟩],
   subjectValueAfterLosses:=90000,qualifyingPaymentsInExcessBeforeFilingDate:=8000}
def laterStateTax (refund : Bool) : StateTaxesAtDeath :=
  {filed:=⟨2021,4,10⟩,paid:=⟨2025,5,2⟩,claimed:=⟨2025,5,5⟩,qualifyingTaxOnCurrentDecedent:=40000,
   timelyRefundClaim:=refund,mailedDisallowance:=some ⟨2025,3,7⟩}

theorem paid_expenses_and_extended_period :
    disallowedClaim.total=98000 ∧ (laterStateTax true).deduction=some 40000 ∧
    (laterStateTax false).deduction=some 0 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
