import California.Income

namespace California
open Lean TaxCode.Individual

deriving instance FromJson, ToJson for Person
deriving instance FromJson, ToJson for Dependent
deriving instance FromJson, ToJson for Household

structure Case where
  year : Nat
  unresolved : List String
  household : Household
  california : Facts
  federalItemize : Option Bool := none
  californiaItemize : Option Bool := none
  deriving FromJson, ToJson, Repr

structure Combined where
  federal : Line
  california : StateLine
  netTax : Int
  deriving ToJson, Repr

/-- Fixed paid SALT is an input. The current-year CA liability never becomes
    another federal deduction. A null US election selects the cheaper federal
    result. A null CA election takes the larger CA deduction. -/
def combine (h : Household) (c : Facts) (us ca : Option Bool) : Combined :=
  let fed := match us with
    | none => form1040 h
    | some e => form1040With { electItemize := some e } h
  let state := individual h c fed.agi fed.taxableSocialSecurity ca
  ⟨fed, state, fed.netTax + state.netTax⟩

theorem state_independent (h : Household) (c : Facts) (i j : Bool) (ca : Option Bool) :
    (combine h c (some i) ca).california = (combine h c (some j) ca).california := by rfl

theorem federal_difference_preserved (h : Household) (c : Facts) (i j : Bool) (ca : Option Bool) :
    (combine h c (some i) ca).netTax - (combine h c (some j) ca).netTax =
    (form1040With {electItemize := some i} h).netTax -
      (form1040With {electItemize := some j} h).netTax := by
  let a := combine h c (some i) ca
  let b := combine h c (some j) ca
  have eq : a.california.netTax = b.california.netTax :=
    congrArg StateLine.netTax (state_independent h c i j ca)
  change a.federal.netTax + a.california.netTax - (b.federal.netTax + b.california.netTax) =
    a.federal.netTax - b.federal.netTax
  omega

def checkScope (year : Nat) (unresolved : List String) : Except String Unit := do
  if year != 2025 then throw "Only the 2025 annual parameters are implemented"
  if !unresolved.isEmpty then throw ("Needs review: " ++ String.intercalate ", " unresolved)

def checkHousehold (h : Household) : Except String Unit := do
  if h.dependents.any (·.monthsWithTaxpayer > 12) then throw "Invalid number of months"
  if h.qualifiedDividends > h.ordinaryDividends || h.wagesSpouse > h.wages ||
      (h.spouse.isNone && h.wagesSpouse != 0) then throw "Inconsistent federal subtotals"
  if [h.wages, h.wagesSpouse, h.ordinaryDividends, h.qualifiedDividends, h.taxableInterest,
      h.taxExemptInterest, h.iraDistributions, h.pensions, h.socialSecurity, h.unemployment,
      h.iraContributions, h.hsaContributions, h.studentLoanInterest, h.educatorExpenses,
      h.qualifiedTips, h.qualifiedOvertime, h.carLoanInterest, h.stateLocalTaxes, h.mortgageInterest,
      h.charitableCash, h.medicalExpenses, h.childCareExpenses, h.retirementContributions,
      h.marketplacePremium, h.benchmarkPremium].any (· < 0) || h.qualifiedTuition.any (· < 0) then
    throw "Unexpected negative amount"

def calculate (r : Case) : Except String Combined := do
  checkScope r.year r.unresolved
  let h := r.household
  let c := r.california
  checkHousehold h
  if h.filing == .mfs && r.federalItemize.isNone then throw "Specify coordinated federal MFS election"
  if c.preferences.isoAdjustment > 0 || c.child.isSome || !c.parent3803.isEmpty ||
      c.early.retirement + c.early.simpleFirstTwoYears + c.early.education + c.early.msa > 0 ||
      c.spouseDependent then
    throw "The pinned 1040 lacks this adjustment. Use state with independent federal AGI."
  let result := combine h c r.federalItemize r.californiaItemize
  checkState h c r.californiaItemize result.california
  return result

/-- Use a separately determined federal AGI for cases outside the pinned
    1040 engine. This path deliberately returns no federal or combined tax. -/
structure StateCase where
  year : Nat
  unresolved : List String
  household : Household
  california : Facts
  federalAGI : Int
  taxableSS : Int
  californiaItemize : Option Bool
  deriving FromJson, ToJson

def calculateState (r : StateCase) : Except String StateLine := do
  checkScope r.year r.unresolved
  checkHousehold r.household
  if r.taxableSS < 0 || r.taxableSS > r.household.socialSecurity then throw "Invalid Social Security split"
  let result := individual r.household r.california r.federalAGI r.taxableSS r.californiaItemize
  checkState r.household r.california r.californiaItemize result
  return result

/-- A joint choice is required for separate filers. The income allocation
    (including community-property division) must have been resolved first. -/
-- RTC 17073.5
def separatePair (a b : Case) : Except String (Combined × Combined) := do
  if a.household.filing != .mfs || b.household.filing != .mfs ||
      a.federalItemize != b.federalItemize || a.californiaItemize != b.californiaItemize then
    throw "MFS elections must agree in each jurisdiction"
  return (← calculate a, ← calculate b)

end California
