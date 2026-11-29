import TaxLaw.ChildInvestments
namespace TaxLaw.ChildRates
open Lean
open TaxCode.Individual

/-- Common taxable amounts, one child, a jointly filing couple
    with a single wage. No identification numbers are accepted. -/
structure Returns where
  parentWages : Nat
  attainedAge : Nat
  fullTimeStudent : Bool
  items : Items
  on8814 : Bool
  on3803 : Bool
  federalPrepaymentsOrWithholding : Bool
  californiaPrepaymentsOrWithholding : Bool
  /-- US citizens, full-year residents and valid SSNs. One
      qualifying dependent child, no joint child return. Assigned
      parents file jointly in both systems. No other earnings,
      credits, insurance subsidies or separate AMT items. -/
  dependencyAndCommonBaseConfirmed : Bool
  /-- Before either election, a child return would be required
      in both jurisdictions. The numbers are gross, not payments. -/
  otherwiseMustFileBothReturns : Bool
  deriving ToJson, FromJson, Repr

def Returns.kid (x : Returns) (ca : Bool) : Taxable.Election :=
  interest ⟨x.attainedAge, x.fullTimeStudent, x.items.total,
    x.otherwiseMustFileBothReturns,false,
    if ca then x.californiaPrepaymentsOrWithholding else x.federalPrepaymentsOrWithholding,
    if ca then x.on3803 else x.on8814⟩

def allowed (x : Returns) : Bool :=
  x.dependencyAndCommonBaseConfirmed && x.otherwiseMustFileBothReturns &&
    x.parentWages ≥ 80000 && x.parentWages ≤ 210000 &&
    Taxable.minor (minorFor x.items x.attainedAge x.fullTimeStudent) &&
    1350 < x.items.total && x.items.total ≤ 30000 &&
    (!x.on8814 || ((Taxable.elect false (x.kid false)).isSome &&
      (shift x.items).total = x.items.total-2700)) &&
    (!x.on3803 || (Taxable.elect true (x.kid true)).isSome)

theorem election_obligation (x : Returns) (ok : allowed x) (state : Bool) :
    (Taxable.elect state (x.kid state)).isSome = (if state then x.on3803 else x.on8814) := by
  simp only [allowed,Bool.and_eq_true,Bool.or_eq_true] at ok
  cases state
  · cases e : x.on8814 <;> simp [e,Taxable.elect,Returns.kid,interest] at *
    grind
  · cases e : x.on3803 <;> simp [e,Taxable.elect,Returns.kid,interest] at *
    grind

def onParent (x : Returns) : Items := if x.on8814 then shift x.items else ⟨0,0,0⟩
def stateTotal (x : Returns) := if x.on3803 then x.items.total - 2700 else 0
def scheduleCA (x : Returns) := (stateTotal x : Int) - (onParent x).total

theorem line8z (x : Returns) (ok : allowed x) :
    (onParent x).total + scheduleCA x = (stateTotal x:Int) ∧
    (x.on8814 = x.on3803 → scheduleCA x = 0) := by
  have empty : Items.total ⟨0,0,0⟩ = 0 := rfl
  simp only [allowed,Bool.and_eq_true,Bool.or_eq_true] at ok
  cases u : x.on8814 <;> cases c : x.on3803 <;>
    simp [scheduleCA,stateTotal,onParent,u,c,empty] at * <;> omega

def parentInput (x : Returns) : Personal.Input :=
  let g := onParent x
  let h : Household :=
    {filing := .mfj, head := {age := 45}, spouse := some {age := 45},
     wages := x.parentWages, dependents := [{age := x.attainedAge, student := x.fullTimeStudent}],
     ordinaryDividends := g.qualifiedDividends, qualifiedDividends := g.qualifiedDividends,
     longTermGains := g.capitalGainDistributions, otherIncome := g.interestOtherOrdinaryDividends}
  let adj := scheduleCA x
  let c := {California.Examples.resident 0 with
      adjustments := {otherAdditions := adj.toNat, otherSubtractions := (-adj).toNat}}
  {base := {California.Examples.owner with
              household := h, california := c,
              federalItemize := some false, californiaItemize := some false},
   otherInvestmentNet := g.interestOtherOrdinaryDividends}

def prepared (x : Returns) (p : Personal.Prepared) : Personal.Prepared :=
  let tax := ((Taxable.elect false (x.kid false)).map (fun t => (t.extraTaxCents+50)/100)).getD 0
  {p with events := {p.events with parentTax := tax},
          state := {p.state with parent3803 := if x.on3803 then [x.items.total] else []}}

theorem two_schedules (x : Returns) (p : Personal.Prepared) :
    let a := (parentInput x).base.california.adjustments
    (a.otherAdditions:Int) - a.otherSubtractions = scheduleCA x ∧
    (prepared x p).state.parent3803 = (if x.on3803 then [x.items.total] else []) ∧
    (x.on8814 = false → (prepared x p).events.parentTax = 0) := by
  simp only [parentInput,prepared,true_and]
  constructor
  · omega
  · intro h
    simp [Taxable.elect,Returns.kid,interest,h]
end TaxLaw.ChildRates
