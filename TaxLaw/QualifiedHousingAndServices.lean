import TaxLaw.PeriodsForForeignServices
import TaxLaw.GrossAndTentative

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open International (HomeCost Return2555)
open TaxCode.Forms.ScheduleD (Inputs)
inductive HousingCharge where
  | rent | utilitiesOtherThanPhone | insurance | otherPermitted | interestTaxOr216 | capital | otherIneligible
  deriving DecidableEq, Repr, ToJson, FromJson
structure AbroadCosts where
  kind : HousingCharge
  amount : Nat
  abroadInQualifyingPeriod : Bool := true
  closestAbode : Bool := true
  familyAbodeUnderAdverseConditions : Bool := false
  lavishOrExtravagantPortion : Nat := 0
  prohibitedPeriod : Bool := false
  deriving Repr, ToJson, FromJson
def permittedExpense (restricted : Bool) (x : AbroadCosts) :=
  let typeOK := x.kind matches .rent | .utilitiesOtherThanPhone | .insurance | .otherPermitted
  if typeOK && x.abroadInQualifyingPeriod && (x.closestAbode || x.familyAbodeUnderAdverseConditions) &&
      !(restricted && x.prohibitedPeriod) then x.amount-x.lavishOrExtravagantPortion else 0

structure StackingBase where
  regular : Inputs
  alternative : Inputs
  amti : Int
  itemizedOrOtherDisallowances : Nat
  deriving Repr, ToJson, FromJson
structure EarnedAbroad where
  period : OverseasPeriod
  -- Cash receipts paid in 2025. Use separate computations for each
  -- spouse and service year; split mixed businesses after net expenses.
  payments : List OverseasPay
  housing : List AbroadCosts
  housingElection : International.ExclusionElection
  servicesElection : International.ExclusionElection
  localityExpenseLimit : Option Nat := none
  priorYearAdditionalEligibleExclusion : Nat := 0
  unusedHousing2024 : Nat := 0
  expensesAttributable44 : Nat := 0
  allocableForeignTaxToExcludedIncome : Nat := 0
  stacking : Option StackingBase := none
  marriedSeparateOrCommunityEarnings : Bool := false
  earnedIncomeExpensesLocalityAnd2024LimitVerified : Bool
  deriving Repr, ToJson, FromJson
def foreignPayOf (x : EarnedAbroad) (serviceYear : Nat) (kind : OverseasPay → Bool) :=
  ((x.payments.filter kind).map (qualifiedLabor (barredTravel x.period) serviceYear)).sum
def approvedExpenses (x : EarnedAbroad) (kind : AbroadCosts → Bool) :=
  ((x.housing.filter kind).map (permittedExpense (barredTravel x.period))).sum
def formEntries (x : EarnedAbroad) : HomeCost :=
  let p := x.period
  let gross := foreignPayOf x 2025 (fun _ => true)
  let staff := foreignPayOf x 2025 (·.source == .employee)
  ⟨⟨hasForeignTaxHome p,ordinary911 p,count911 p,gross⟩,staff,approvedExpenses x (fun _ => true),
    x.localityExpenseLimit,x.housingElection,x.servicesElection,x.expensesAttributable44,x.unusedHousing2024⟩
def approvedAbroad (x : EarnedAbroad) :=
  let e := formEntries x
  let p := x.period
  let w := e.worker
  -- The hardship exception waives the ordinary duration tests only.
  let permitted := p.departed.any (fun d => waiverDays d > 0)
  let cost := International.lines2555 e
  let waived := permitted && w.qualifyingDays2025 > 0 && (e.earnings.chose || e.housing.chose) &&
    International.ready e.housing && International.ready e.earnings && w.foreignWagesInPeriod > 0 &&
    e.employerProvided ≤ w.foreignWagesInPeriod &&
    e.disallowedAboveLineExpense44 ≤ cost.housingExcluded+cost.earnedExcluded &&
    (e.oneYearOnlyCarry == 0 || (e.housing.chose && e.employerProvided < w.foreignWagesInPeriod))
  x.earnedIncomeExpensesLocalityAnd2024LimitVerified &&
    (International.verifiedCost e || waived) &&
    x.housing.all (fun c => c.lavishOrExtravagantPortion ≤ c.amount) &&
    x.priorYearAdditionalEligibleExclusion ≤ foreignPayOf x 2024 (fun _ => true)

def overseasAmounts (x : EarnedAbroad) : Option Return2555 :=
  if approvedAbroad x then
    let r := International.lines2555 (formEntries x)
    some {r with netExcluded := r.netExcluded+x.priorYearAdditionalEligibleExclusion}
  else none
def costAndPay (days : Nat) : EarnedAbroad :=
  {period := ordinaryPeriod days,payments := [{source := .employee,amount := 205000}],
   housing := [{kind := .rent,amount := 40200},{kind := .utilitiesOtherThanPhone,amount := 2500}],
   servicesElection := ⟨true,some 2019,false⟩,housingElection := ⟨true,none,false⟩,
   allocableForeignTaxToExcludedIncome := 37050,
   stacking := some ⟨⟨.single,76050,0,0,0,0⟩,⟨.single,76050,0,0,0,0⟩,91800,0⟩,
   earnedIncomeExpensesLocalityAnd2024LimitVerified := true}
def sharedFunding : EarnedAbroad :=
  {costAndPay 330 with
    payments := [{source := .employee,amount := 102500},{source := .selfService,amount := 102500},
                  {source := .employee,amount := 10000,serviceYear := 2024}],
    priorYearAdditionalEligibleExclusion := 3500, unusedHousing2024 := 2000,stacking := none,
    allocableForeignTaxToExcludedIncome := 0}
theorem separate_years_and_spending :
    (overseasAmounts sharedFunding).map (fun r => (r.netExcluded,r.currentDeducted,r.pastDeducted)) =
      some (142600,9100,2000) ∧
    permittedExpense false ⟨.insurance,500,true,false,true,75,false⟩ = 425 ∧
    permittedExpense true ⟨.insurance,500,true,false,true,75,true⟩ = 0 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
