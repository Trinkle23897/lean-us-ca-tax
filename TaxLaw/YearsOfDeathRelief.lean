import TaxLaw.WhenDeathReliefApplies
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Victim Relief firstWas unpaidAlso)
open California (Date)

/-- One §692 claim and calendar year. For service, startYear
    is first zone service. Otherwise it is injury or illness.
    For a missing person choose the statutory lower bound, or
    actual death if later. A pending determination needs review. -/
structure ReliefYear where
  route : Death692
  startYear : Nat
  death : Date
  missing6013 : Bool
  determination556 : Option Date
  vietnam : Bool
  combatTermination : Option Date
  year : Nat
  deriving Repr, ToJson, FromJson

def ReliefYear.deathYear (x : ReliefYear) :=
  if x.missing6013 then max x.death.year (x.determination556.map Date.year |>.getD 0)
  else x.death.year

def ReliefYear.victim (x : ReliefYear) : Victim :=
  match x.route with
  | .service .. => .combat x.startYear
  | .employed .. => .employedAction x.startYear
  | _ => .specified x.startYear

def ReliefYear.limited (x : ReliefYear) :=
  x.missing6013 && !x.vietnam && x.year>x.death.year &&
  x.combatTermination.any (fun d => x.year>d.year+2)

def ReliefYear.validDates (x : ReliefYear) : Bool :=
  x.death.valid && x.year>0 && x.startYear>0 && x.startYear≤x.death.year &&
  (!x.missing6013 || x.determination556.any Date.valid) &&
  x.combatTermination.all Date.valid &&
    (match x.route with
     | .specified d .. => d.stamp≤x.death.stamp && d.year≤x.startYear
     | _ => true)

inductive ReliefScope where
  | outside | unpaidBeforeService | subtitleA | chapter1ExceptReserved
  deriving Repr, ToJson, DecidableEq

/-- The combat cap limits years added by the missing-person
    fiction only. An absent combatTermination means the zone
    has no designated termination date. -/
def scopeFor (x : ReliefYear) : ReliefScope :=
  if x.year>x.deathYear then .outside else
    match x.victim with
    | .combat y => if x.year<y then .unpaidBeforeService
        else if x.limited then .outside else .subtitleA
    | .employedAction y => if x.year+1<y then .outside else .subtitleA
    | .specified y => if x.year+1<y then .outside else .chapter1ExceptReserved

def years692 (x : ReliefYear) :=
   if !x.validDates then none
   else (eligible692 x.route).map (fun ok => if ok then scopeFor x else .outside)

def CoveredYear (x : ReliefYear) (s : ReliefScope) : Prop :=
    match x.victim with
    | .combat y =>
      (x.year> x.deathYear ∧ s=.outside) ∨ (x.year≤x.deathYear ∧
        ((x.year<y ∧ s=.unpaidBeforeService) ∨ (x.year≥y ∧
          ((x.limited ∧ s=.outside) ∨ (¬x.limited ∧ s=.subtitleA)))))
    | .employedAction y =>
      (firstWas (.employedAction y) ≤ x.year ∧ x.year ≤ x.deathYear ∧ s=.subtitleA) ∨
      ((x.year<firstWas (.employedAction y) ∨ x.year>x.deathYear) ∧ s=.outside)
    | .specified y =>
      (firstWas (.specified y) ≤ x.year ∧ x.year ≤ x.deathYear ∧ s=.chapter1ExceptReserved) ∨
      ((x.year<firstWas (.specified y) ∨ x.year>x.deathYear) ∧ s=.outside)

theorem years_and_kinds (x : ReliefYear) (s : ReliefScope) :
    years692 x=some s ↔ x.validDates ∧ knownDate692 x.route ∧
    ((Eligible692 x.route ∧ CoveredYear x s) ∨ (¬Eligible692 x.route ∧ s=.outside)) := by
  have good := covered_deaths x.route true
  have bad := covered_deaths x.route false
  have rule : scopeFor x=s ↔ CoveredYear x s := by
    cases w : x.victim <;> simp [scopeFor,w,CoveredYear,firstWas] <;> grind
  cases t : eligible692 x.route with
  | none => simp [t,years692] at *; grind
  | some b => cases b <;> simp [years692,t] at * <;> grind

def missing692 (vn : Bool) : ReliefYear :=
  ⟨.service true false true,2020,⟨2021,2,4⟩,true,some ⟨2025,8,15⟩,vn,some ⟨2022,4,12⟩,2025⟩

theorem cap_excepts_vietnam :
   years692 (missing692 false)=some .outside ∧
   years692 (missing692 true)=some .subtitleA ∧
   years692 {missing692 false with year:=2024}=some .subtitleA := by decide +kernel
end TaxLaw.FiduciaryLaw
