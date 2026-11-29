import TaxLaw.WageYearWithExercise
namespace TaxLaw.MinimumLaw
open Lean
structure OptionYears where
  year1 : YearOfExercise
  wages2025 : Nat
  deriving Repr, ToJson, FromJson

/-- One earner with equal income-tax and Medicare wages before the
    option disposition. There are no dependents or special deductions. -/
def combined (p : OptionYears) : Personal.Input :=
  let previous : Minimum.Prior := ⟨usWorksheet p.year1,stateWorksheet p.year1⟩
  let b := Cases.baseline
  let f := filed p.year1
  let household := {b.base.household with
    filing := f, wages := p.wages2025,
    spouse := if p.year1.marriedJoint then some {age := 35} else none}
  {b with
    base := {b.base with household}, option := some p.year1.shares,
    prior2024? := some ⟨2024,f,true,true,true,none,some previous⟩}

def incomeOnExercise (p : OptionYears) (v : Personal.Output) (ca : Bool) : PriorYears :=
  let a := opened ca p.year1
  let tax := if ca then v.california.source.regular else v.federal.line.regularTax
  let tmt := if ca then v.california.source.tmt else v.federal.audit.netTentative
  let priority := if ca then v.california.exemptionCredit else 0
  ⟨⟨false,[⟨2024,a.imposed,a.exclusionOnly,0⟩],[],tax.toNat,0,tmt.toNat⟩,
    supporting p.year1,(tax-priority-tmt).toNat⟩

def heldSpread (p : OptionYears) :=
  let s := p.year1.shares
  (s.shares - (s.sales2025.map ISO.Sale.shares).sum) * (s.valueAtExercise - cost s)

def saleDifference (v : ISO.Disposed) := (v.wages:Int) + v.gain - (v.amtWages + v.amtGain)

def reconcile (p : OptionYears) (v : Personal.Output) (h : History.Closing) :=
  v.events.option.heldAMTBasis == v.events.option.heldRegularBasis + heldSpread p &&
  v.events.option.exerciseAddition == 0 &&
  (v.events.option.sales.map saleDifference).sum + heldSpread p == (bargain p.year1.shares:Int) &&
  availablePrior none (incomeOnExercise p v false) == some h.federalMTC &&
  availablePrior (some false) (incomeOnExercise p v true) == some h.californiaMTC &&
  v.federal.line.nonrefundableCredits == h.federalMTC.allowed &&
  v.california.creditsUsed.aboveTMT == h.californiaMTC.allowed

/-- Allow full use of a $3,000 capital loss after the 2025 federal
    standard deduction. Below this floor use the general prior-return
    path with taxable income and separate loss worksheets. -/
def returnFits (p : OptionYears) :=
  supporting p.year1 && p.wages2025 ≥ 3000 + (if p.year1.marriedJoint then 31500 else 15750)

def soldAndHeld (p : OptionYears) : Except String Personal.Output := do
  if !returnFits p then throw "Verify share transfers and both wage returns, including the usable loss deduction."
  let v ← Personal.calculate (combined p)
  let some h := v.transition? | throw "Review the preceding year's return."
  if reconcile p v h then Except.ok v
  else Except.error "Prior-year spread, remaining shares or amounts used for tax credits differ."

def OnBoth (p : OptionYears) (v : Personal.Output) :=
  returnFits p ∧ Personal.calculate (combined p) = .ok v ∧
  ∃ h, v.transition? = some h ∧ reconcile p v h

theorem balances_required (p : OptionYears) (v : Personal.Output) :
    soldAndHeld p = .ok v ↔ OnBoth p v := by
  cases k : returnFits p <;> simp [soldAndHeld,OnBoth,k]
  · intro h
    cases h
  cases t : Personal.calculate (combined p) <;> simp only [Bind.bind,Except.bind]
  · simp
  rename_i r
  cases b : r.transition? <;> simp <;> grind

def saleProceeds (d n : Nat) : OptionYears := ⟨marchSale d n,100000⟩
def jointShares (salary : Nat) : OptionYears :=
  ⟨{(marchSale 14 1000) with marriedJoint := true},salary⟩
end TaxLaw.MinimumLaw
