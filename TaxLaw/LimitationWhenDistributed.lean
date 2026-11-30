import TaxLaw.RevisingForeignShareBasis

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
structure ReleasedTax where
  corporateIncluderOr962 : Bool
  current951Taxes : Nat
  tested : TestedAllocation
  under959a : Bool
  under959b : Bool
  incomeYearEnd : Date
  inclusionFrom951A : Bool
  directDistributionLevy : Nat
  taxesOfCFCOnDistribution : Nat
  deemedByDomesticPreviously : Nat
  oldPreOctober1993Computation : Option Nat := none
  creditAtInclusion : Bool
  noTaxesAtInclusion : Bool
  claimCreditNow : Bool
  beginningExcessLimit : Nat
  chapterTax : Nat
  eligibleDistributionTaxesForIncrease : Nat
  inclusionIncreaseToCurrentLimit : Nat
  additionalCreditsDueToInclusion : Nat
  laterCarrybackOnlyFromAddedRoom : Nat
  post1993LedgerAndAllocationsVerified : Bool
  deriving Repr, ToJson, FromJson
structure LimitOnPTEP where
  deemedOn951 : Nat
  deemedOn951A : Nat
  foreignToForeign : Nat
  domesticDeemedDistribution : Nat
  distributionBeforeCut : Nat
  afterCutBefore904 : Nat
  additionalLimit : Nat
  overpayment : Nat
  excessAdded : Nat
  excessEnding : Nat
  noDeduction164 : Bool
  deriving Repr, DecidableEq, ToJson
def releasePTEPCredit (x : ReleasedTax) : Option LimitOnPTEP := do
  let result ← netInclusion951A x.tested
  guard (x.post1993LedgerAndAllocationsVerified && x.incomeYearEnd.valid && x.incomeYearEnd.year ≤ 2025 &&
    x.deemedByDomesticPreviously ≤ x.taxesOfCFCOnDistribution && !(x.under959a && x.under959b) &&
    (!x.inclusionFrom951A || x.incomeYearEnd.year ≥ 2018))
  let corp := x.corporateIncluderOr962
  let new := x.taxesOfCFCOnDistribution-x.deemedByDomesticPreviously
  let carried := if x.under959b then new else 0
  let domestic := if corp && x.under959a then new else 0
  let paid := if x.under959a then domestic+x.directDistributionLevy else 0
  let credit := Overseas.creditOnPTEP x.incomeYearEnd x.inclusionFrom951A paid
  let eligible := x.claimCreditNow && (x.creditAtInclusion || x.noTaxesAtInclusion) && x.under959a
  guard (x.eligibleDistributionTaxesForIncrease ≤ paid)
  let draw := if eligible && x.oldPreOctober1993Computation.isNone then
               min x.eligibleDistributionTaxesForIncrease x.beginningExcessLimit else 0
  let extra := if eligible then x.oldPreOctober1993Computation.getD draw else 0
  let add := x.inclusionIncreaseToCurrentLimit-x.additionalCreditsDueToInclusion-x.laterCarrybackOnlyFromAddedRoom
  return ⟨if corp then x.current951Taxes else 0,if corp then result.creditBeforeLimit else 0,
    carried,domestic,paid,credit,extra,extra-x.chapterTax,add,x.beginningExcessLimit-draw+add,
    x.under959a && x.creditAtInclusion && !x.claimCreditNow⟩
def section960Rows (x : ReleasedTax) : List Finding :=
  let r := releasePTEPCredit x
  let ok := r.isSome
  let tax := fun f => optionalAmount (r.map f)
  let n := amountIf ok
  let c := ok && x.corporateIncluderOr962
  let group := Overseas.aggregate (allTested x.tested)
  let numerator := Overseas.low2025 group
  let ratio := ratioIf c numerator group.positive
  [tax LimitOnPTEP.deemedOn951 ++ reviewIf (!ok) "Confirm annual credits, applicable inclusion year and excess account.",
   tax LimitOnPTEP.distributionBeforeCut,
   tax LimitOnPTEP.domesticDeemedDistribution,
   amountIf (c && x.under959a) x.taxesOfCFCOnDistribution,amountIf (c && x.under959a) x.deemedByDomesticPreviously,
   tax LimitOnPTEP.foreignToForeign,amountIf (ok && x.under959b) x.taxesOfCFCOnDistribution,
   amountIf (ok && x.under959b) x.deemedByDomesticPreviously,
   n x.beginningExcessLimit,
   instructionIf (x.creditAtInclusion || x.noTaxesAtInclusion) "Inclusion-year election or no foreign tax.",
   instructionIf (x.claimCreditNow && x.under959a) "Credit election for the distribution year.",
   n x.eligibleDistributionTaxesForIncrease,tax LimitOnPTEP.additionalLimit,n x.beginningExcessLimit,
   tax LimitOnPTEP.excessAdded,n x.inclusionIncreaseToCurrentLimit,n x.additionalCreditsDueToInclusion,
   n x.laterCarrybackOnlyFromAddedRoom,tax LimitOnPTEP.excessEnding,optionalAmount x.oldPreOctober1993Computation,
   instructionIf (r.any (·.noDeduction164)) "Distribution-year deduction restriction.",
   instructionIf x.creditAtInclusion "Elected credit at inclusion.",
   instructionIf (!x.claimCreditNow) "No distribution-year credit election.",
   amountIf (r.any (·.noDeduction164)) 0,tax LimitOnPTEP.overpayment,
   tax LimitOnPTEP.deemedOn951A ++ ratioIf c 80 100,ratio,amountIf c group.allocableTax,
   ratio,amountIf c numerator,amountIf c group.positive,amountIf c group.allocableTax,
   tax LimitOnPTEP.afterCutBefore904 ++ dateIf (ok && x.inclusionFrom951A) x.incomeYearEnd,
   instructionIf ok "Foreign income, war profits and excess profits taxes include qualifying in-lieu taxes.",
   instructionIf ok "Use separate annual groups and any required tax redeterminations."]
def releasingTestedIncome (day : Nat) : ReleasedTax :=
  {corporateIncluderOr962 := true,current951Taxes := 3000,tested := twoTestedFirms,under959a := true,under959b := false,
   incomeYearEnd := ⟨2025,6,day⟩,inclusionFrom951A := true,directDistributionLevy := 700,
   taxesOfCFCOnDistribution := 500,deemedByDomesticPreviously := 200,creditAtInclusion := true,
   noTaxesAtInclusion := false,claimCreditNow := true,beginningExcessLimit := 800,chapterTax := 12000,
   eligibleDistributionTaxesForIncrease := 1000,inclusionIncreaseToCurrentLimit := 2000,
   additionalCreditsDueToInclusion := 1100,laterCarrybackOnlyFromAddedRoom := 150,post1993LedgerAndAllocationsVerified := true}
theorem inclusion_and_payment_rates_differ :
    (releasePTEPCredit (releasingTestedIncome 28)).map (·.afterCutBefore904) = some 1000 ∧
    releasePTEPCredit (releasingTestedIncome 29) = some ⟨3000,6720,0,300,1000,900,800,0,750,750,false⟩ :=
    by constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
