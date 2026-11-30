import TaxLaw.IncomeAfterDeath
import TaxLaw.CharitableRemainder

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open TrustIncome

structure LegacyESOP where
  stockFromEstateToCRT : Bool := false
  decedentDied : Nat := 0
  established : Nat := 0
  familyValueBP : Nat := 0
  planValueBPAfter : Nat := 0
  notTraded : Bool := false
  oneStockClass : Bool := false
  noDeduction404 : Bool := false
  employerContributionTreatment : Bool := false
  writtenConsent : Bool := false
  nondiscriminatory : Bool := false
  participantVotesAllocated : Bool := false
  independentVotesUnallocated : Bool := false
  trusteeRelatedToDecedent : Bool := false
  trusteeShareBP : Nat := 0
  rights409h : Bool := false
  suspenseAndAnnualAdditionsLimits : Bool := false
  unallocatedPassToCharityOnTermination : Bool := false
  allocatedToFamily : Bool := false
  largestAttributedShareBPInTestingPeriods : Nat := 0
  fairValueAllocated : Nat := 0
  compensation : Nat := 0
  adjustedDollarsBeforeRounding : Nat := 30000
  limit415AfterOtherAdditions : Nat := 0
  laterTerminationFailure : Bool := false
  estateTaxIncreaseAndCompoundedInterest : Nat × Nat := (0,0)
  deriving Repr, ToJson, FromJson

namespace LegacyESOP
def independent (x : LegacyESOP) := !x.trusteeRelatedToDecedent && x.trusteeShareBP≤500
def terms (x : LegacyESOP) :=
  x.nondiscriminatory && x.participantVotesAllocated && x.independentVotesUnallocated && x.independent &&
   x.rights409h && x.suspenseAndAnnualAdditionsLimits && x.unallocatedPassToCharityOnTermination
def historical (x : LegacyESOP) :=
  x.decedentDied>0 && x.decedentDied<19990101 && x.established>0 && x.established≤19960801 &&
    x.familyValueBP≤1000 && x.planValueBPAfter≥6000 && x.planValueBPAfter≤10000
def qualified (x : LegacyESOP) :=
  x.stockFromEstateToCRT && x.terms && x.historical && x.notTraded && x.oneStockClass &&
   x.noDeduction404 && x.employerContributionTreatment && x.writtenConsent
def ceiling (x : LegacyESOP) := 5000*(max 30000 x.adjustedDollarsBeforeRounding/5000)
def allocation (x : LegacyESOP) :=
  min x.limit415AfterOtherAdditions (min x.ceiling (x.compensation/4))
def lines (x : LegacyESOP) : List EstimateLine :=
  let t := metTest
  let enabled := x.qualified
  let five := decide (x.largestAttributedShareBPInTestingPeriods>500)
  let stock := x.notTraded && x.oneStockClass
  let forbidden := enabled && (x.allocatedToFamily || five)
  let failure := enabled && x.laterTerminationFailure
  let due := x.estateTaxIncreaseAndCompoundedInterest
  [t enabled,t (x.stockFromEstateToCRT && x.decedentDied>0 && x.decedentDied<19990101),
   t x.noDeduction404,t x.terms,t x.employerContributionTreatment,t x.writtenConsent,
   t x.historical,t (x.established>0 && x.established≤19960801),t (x.familyValueBP≤1000),t (x.planValueBPAfter≥6000),
   t x.terms,t x.nondiscriminatory,t x.participantVotesAllocated,t (x.independentVotesUnallocated && x.independent),
   t x.rights409h,baseLine (enabled && x.suspenseAndAnnualAdditionsLimits) x.allocation,
   t x.unallocatedPassToCharityOnTermination,t x.independent,t stock,t x.notTraded,t x.oneStockClass,t forbidden,
   t x.allocatedToFamily,t five,baseLine forbidden x.fairValueAllocated,t five,
   taxLine forbidden "Check §4979A employer excise tax.",
   baseLine failure (due.1+due.2),baseLine failure due.1,baseLine failure due.2,
   baseLine enabled (min x.ceiling (x.compensation/4)),baseLine enabled 30000,
   fractionLine enabled x.compensation 4,baseLine enabled x.ceiling]
end LegacyESOP

structure CharitablePayment where
  trust : Remainder
  additionalUnitrustContributionFMV : Nat := 0
  additionalRemainder7520 : Nat := 0
  contingencyEndsPaymentEarlierOrAtSameTime : Bool := false
  esop : LegacyESOP := {}
  deriving Repr, ToJson, FromJson

namespace CharitablePayment
def valid (x : CharitablePayment) := qualifies x.trust && x.trust.remainder7520≤x.trust.fundingMarket
def segregate (x : CharitablePayment) :=
  x.valid && x.trust.kind != .annuity && 10*x.additionalRemainder7520<x.additionalUnitrustContributionFMV
def nextYear (x : CharitablePayment) (netValue accountingIncome ordinary gain other : Nat) : CharitablePayment :=
  let p := x.trust
  let s := carried p
  {x with trust:=
    {p with lastAnnualNetValue:=netValue,fiduciaryIncome:=accountingIncome,missedPreviously:=makeupAfter p,
            ordinaryBalance:=p.ordinaryBalance-s.top+ordinary,capitalBalance:=p.capitalBalance-s.next+gain,
            otherBalance:=p.otherBalance-s.third+other}}
def lines (x : CharitablePayment) : List EstimateLine :=
  let p := x.trust
  let a := x.valid
  let annuity := a && p.kind== .annuity
  let unit := a && p.kind != .annuity
  let makeup := unit && p.kind== .netIncome true
  let net := makeup || (unit && p.kind== .netIncome false)
  let d := carried p
  let t := metTest
  let val := baseLine a
  let extra := x.additionalUnitrustContributionFMV
  let contingency := a && x.contingencyEndsPaymentEarlierOrAtSameTime
  [t a,val (payment p),val d.top,val d.next,val d.third,val d.remaining,val p.capitalBalance,
   val 0,val p.usUBTI ++ taxLine a ("California UBTI tax $" ++ toString (trustUBTI p.californiaUBTI)),
   taxLine a "§664(c)(2) liability is an excise tax.",t a,
   t annuity,baseLine annuity (payoutRate p),t annuity,t annuity,baseLine annuity p.remainder7520,
   t unit,baseLine unit (payoutRate p),t unit,t unit,
   rateAtRow unit p.remainder7520 p.fundingMarket ++ rateAtRow (unit && extra>0) x.additionalRemainder7520 extra,
   t net,baseLine net (min (payoutRate p) p.fiduciaryIncome),
   baseLine makeup (payment p-payoutRate p) ++ baseLine makeup (makeupAfter p),
   t x.segregate,baseLine (unit && extra>0) extra,t x.segregate,
   taxLine x.segregate "Test the added contribution as a separate trust.",
   rateAtRow a (max 500 p.fixedRateBP) 10000,t contingency,
   taxLine contingency "Disregard the contingency in valuation.",t contingency] ++ x.esop.lines
end CharitablePayment

def laterUnitrust : CharitablePayment :=
  {trust:=trustCase (.netIncome true) 8000, additionalUnitrustContributionFMV:=30000,
   additionalRemainder7520:=2999}

theorem missed_payment_and_priority_carry :
    let next := laterUnitrust.nextYear 1200000 64000 10000 10000 1000
    carried laterUnitrust.trust=⟨25000,28000,6000,6000⟩ ∧ next.trust.missedPreviously=3000 ∧
    payment next.trust=63000 ∧ carried next.trust=⟨10000,10000,1000,42000⟩ ∧
    laterUnitrust.segregate=true ∧
    ({laterUnitrust with additionalRemainder7520:=3000} : CharitablePayment).segregate=false := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
