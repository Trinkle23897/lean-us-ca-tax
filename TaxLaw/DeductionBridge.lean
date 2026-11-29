import TaxLaw.DeductionPaths
import TaxLaw.Income
namespace TaxLaw.DeductionRules
open Lean
open TaxCode.Individual Definitions

theorem additional_units (f : Filing) (p : Person) :
    B.additionalUnit f = (if f = .single ∨ f = .hoh then 2000 else 1600) ∧
    B.personBoxes p = (if p.age ≥ 65 then 1 else 0) + (if p.blind then 1 else 0) := by
  cases f <;> simp [B.additionalUnit, B.personBoxes]

theorem both_boxes (h : Household) (b : B.Facts) (p : Person) (isSpouse : h.spouse = some p) :
    B.additionalCount h b = B.personBoxes h.head +
      (if h.filing = .mfj ∨ h.filing = .mfs ∧ b.spouseNoIncomeNotDependent
       then B.personBoxes p else 0) := by
  unfold B.additionalCount
  rw [isSpouse]
  cases h.filing <;> simp

theorem date_used (s : SeparateSpouse) :
    let d := s.died?.getD (California.Date.mk 2025 12 31)
    s.close = d ∧
    s.units = (if (California.Statute.tomorrow d).stamp ≥
      (s.born.year+65)*10000 + s.born.month*100 + s.born.day then 1 else 0) +
      (if sight s.sightAtCloseOrDeath then 1 else 0) := by
  simp [SeparateSpouse.close,SeparateSpouse.units,SeparateSpouse.senior,SeparateSpouse.anniversary,California.Date.stamp]

def usFacts (x : Personal.Input) (p : Personal.Prepared) (it : Bool) : DeductionFacts :=
  let h := withScheduleCQbi p.h
  ⟨h,{Personal.deductions x p.events.excludedWages it with spouseItemizes := h.filing == .mfs && it},
    x.base.californiaItemize == some true, p.state.spouseDependent,
    p.state.items.dependentExtraEarned,false,false,false⟩

def stateFacts (x : Personal.Input) (p : Personal.Prepared) (u : Personal.Federal) : DeductionFacts :=
  {usFacts x p u.audit.itemizing with
    household := p.stateHousehold
    eitherItemizesCalifornia := (Personal.finish x p u).california.itemizing}

theorem line1040 (x : Personal.Input) (p : Personal.Prepared) (it : Bool) :
    let q := usFacts x p it
    let u := (Personal.federal x p it).line
    u.standardDeduction = usStandard q + spouseExtra q.household.filing it x.elections.separateSpouse? ∧
      u.deduction = if it then u.itemized else u.standardDeduction := by
  constructor
  · change Standard.standard (usFacts x p it).household (usFacts x p it).federal
      (usFacts x p it).spouseDependent (usFacts x p it).otherEarned + _ = _
    apply congrArg (fun v : Int => v + spouseExtra (usFacts x p it).household.filing it x.elections.separateSpouse?)
    simp only [usStandard,barred,usFacts,Standard.standard,Personal.deductions]
    grind
  · rfl

theorem line540 (x : Personal.Input) (p : Personal.Prepared) (u : Personal.Federal) :
    let ca := (Personal.finish x p u).california
    ca.standardDeduction = caStandard (stateFacts x p u) ∧
      ca.deduction = if ca.itemizing then ca.itemizedDeduction.forRegular else ca.standardDeduction := by
  let s := California.individual p.stateHousehold p.state u.line.agi u.line.taxableSocialSecurity x.base.californiaItemize
  constructor
  · change (if p.stateHousehold.filing == .mfs && s.itemizing then 0 else s.standardDeduction) = _
    simp only [caStandard,barred,stateFacts,usFacts,Bool.false_or]
    rfl
  · change (if s.itemizing then s.itemizedDeduction.forRegular else s.standardDeduction) =
      if s.itemizing then s.itemizedDeduction.forRegular else
        if p.stateHousehold.filing == .mfs && s.itemizing then 0 else s.standardDeduction
    cases s.itemizing <;> simp

def exampleSpouse (birthDay : Nat) : SeparateSpouse :=
  ⟨⟨1961,1,birthDay⟩,none,.measured ⟨20,200,240⟩ true false,.noIncome,false,false⟩

-- 100,000 income and payments allocable to this spouse, no joint tax
-- benefit assigned twice. The earnings have already been allocated.
def sample (day : Nat) (federal california : Bool) : Personal.Input :=
  let h : Household := {filing := .mfs,head := ⟨35,false⟩,wages := 100000,stateLocalTaxes := 8000}
  {base := {year := 2025,unresolved := [],household := h,
             california := {residence := .resident,items := {propertyPaid := 7000}},
             federalItemize := some federal,californiaItemize := some california},
   elections := {mfsApartAllYear := true, separateSpouse? := some (exampleSpouse day)}}
end TaxLaw.DeductionRules
