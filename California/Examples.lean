import California.Equity

namespace California.Examples
open TaxCode.Individual

/-- Public x3000.json, index 1084. No other facts are taken from a real
    household. Property tax is varied because the input only says paid SALT. -/
def household1085 : Household :=
  { filing := .mfj, head := { age := 22 }, spouse := some { age := 26 },
    dependents := [{ age := 12 }, { age := 6 }, { age := 22, student := true }],
    wages := 626301, wagesSpouse := 28713, taxableInterest := 169,
    ordinaryDividends := 20000, qualifiedDividends := 20000, longTermGains := 2643946,
    stateLocalTaxes := 48979, mortgageInterest := 7292, charitableCash := 1008,
    medicalExpenses := 6690, childCareExpenses := 17204, qualifiedTuition := [9000] }

def resident (property : Nat) : Facts :=
  { residence := .resident, items := { propertyPaid := property } }

def high (property : Nat) (itemize : Bool) :=
  combine household1085 (resident property) (some itemize) none

def exampleCase : Case :=
  { year := 2025, unresolved := [], household := household1085, california := resident 48979 }

def worker : Household := { filing := .single, head := { age := 35 }, wages := 100000 }

def owner : Case := { year := 2025, unresolved := [], household := worker, california := resident 0 }
def stock : Equity.Sale := ⟨⟨2016,2,12⟩, ⟨2025,8,10⟩, 1000000, 10000, 0, true⟩
def firm : Equity.Company :=
  ⟨91160, { financial := false, status := .franchise, incomeBeforeNOL := 100000,
            suspensionIncome := 100000, scheduleP := {beforeACE := 100000, ace := 100000} }⟩

def nonresidentCase : Case :=
  { year := 2025, unresolved := [], household := worker,
    california := { residence := .nonresident ⟨40000, 0⟩, items := { propertyPaid := 0 } } }

def youngFamily : Case :=
  { year := 2025, unresolved := [],
    household := {
      filing := .hoh, head := { age := 24 }, wages := 9750,
      dependents := [{age := 4}, {age := 7}, {age := 8}] },
    california := {
      residence := .resident, items := { propertyPaid := 0 },
      claims := { earned := some {
        earned := 9750, compensation := 9750, investments := 0, daysInCalifornia := 365,
        qualifyingChildren := 3, childUnderSix := true, eligibleHeadFosterHistory := true } } } }

def isoState : StateCase :=
  { year := 2025, unresolved := [], household := worker, federalAGI := 100000, taxableSS := 0,
    california := {
      residence := .resident, items := { propertyPaid := 0 },
      preferences := { isoAdjustment := isoSpread 400000 100000 false } },
    californiaItemize := none }

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- This holds for every legally possible paid-tax split. The algebra does
    not require that it be one of the two extreme cases. -/
theorem household_saving (property : Nat) :
    (high property false).netTax - (high property true).netTax = 2070 := by
  unfold high
  rw [federal_difference_preserved]
  decide +kernel

theorem split_sensitivity :
    (high 48979 true).california.netTax = 387775 ∧ (high 48979 true).netTax = 1192293 ∧
    (high 0 true).california.netTax = 387781 ∧ (high 0 true).netTax = 1192299 := by
  decide +kernel

theorem nonresident_example :
    (calculate nonresidentCase).toOption.map (fun r =>
      (r.california.source.taxable, r.california.netTax, r.netTax)) =
      some (37718, 2021, 15476) := by decide +kernel

theorem iso_example :
    (calculateState isoState).toOption.map (fun r => (r.amt, r.netTax)) =
      some (17212, 22268) := by decide +kernel

theorem refundable_example :
    (calculate youngFamily).toOption.map (fun r => r.california.refundable) =
      some ⟨3720, 1189, 1189⟩ := by decide +kernel

theorem stock_sale :
    (calculate owner).toOption.map (fun t => (t.federal.netTax, t.california.netTax)) =
      some (13455, 5056) ∧
    (Equity.sell owner stock).toOption.map (fun t =>
      (t.result.federal.netTax, t.result.california.netTax, t.result.netTax)) =
      some (13455, 116225, 129680) := by decide +kernel

theorem company :
    let t := Equity.company firm
    (t.federal, t.california.tax, t.netTax) = (19144, 8840, 27984) := by decide +kernel

end California.Examples
