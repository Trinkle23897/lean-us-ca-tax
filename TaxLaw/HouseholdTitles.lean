import TaxLaw.FilingAtDeath
namespace TaxLaw.Assess
open Lean
open California (Date)
open Taxable (HeadCandidate)
deriving instance ToJson,FromJson,Repr for HeadCandidate
inductive Death where
  | actual (on : Date)
  | missing (evidence : MissingEntry)
  deriving Repr,ToJson,FromJson
def Death.reference : Death → Option Date
  | .actual t => some t
  | .missing q => acceptedDate q
def Death.valid : Death → Bool
  | .actual t => t.valid && t.year ≤ 2025
  | .missing m => m.inStatusThrough.valid &&
     (m.deathDetermined37usc556or5usc5566.toList ++ m.terminationDesignated112.toList).all Date.valid
structure Surviving where
  spouse : Death
  remarriedBeforeEnd : Bool
  jointInDeathYearDisregarding6013a3 : Bool
  dependentSonDaughterOrStepWholeYearUnder152WithDisregards : Bool
  entitledTo151 : Bool
  maintenance : Kin.Cost
  deriving Repr,ToJson,FromJson
def deceasedSpouse (q : Surviving) :=
  q.spouse.reference.any fun d => Taxable.survivor
     ⟨.inl d.year,q.remarriedBeforeEnd,q.jointInDeathYearDisregarding6013a3,q.maintenance,
         q.dependentSonDaughterOrStepWholeYearUnder152WithDisregards && q.entitledTo151⟩
def WidowTerms (q : Surviving) :=
   (∃ d ∈ q.spouse.reference, d.year = 2023 ∨ d.year = 2024) ∧
    ¬q.remarriedBeforeEnd ∧ q.jointInDeathYearDisregarding6013a3 ∧
    q.dependentSonDaughterOrStepWholeYearUnder152WithDisregards ∧ q.entitledTo151 ∧
    q.maintenance.paid ≤ q.maintenance.total ∧ q.maintenance.total < 2*q.maintenance.paid
theorem skipping_no_year (q : Surviving) : deceasedSpouse q ↔ WidowTerms q := by
   cases h : q.spouse.reference <;>
    simp [deceasedSpouse,WidowTerms,PersonalLaw.survivor_2025,PersonalLaw.deathYear,h,and_assoc]

structure TitleFacts where
  status : Paired
  priorDeath : Option Surviving
  spouseNonresidentAlienAnyTime : Bool
  filerNonresidentAlienAnyTime : Bool
  qualifyingPersons : List HeadCandidate
  deriving Repr,ToJson,FromJson
structure TitleOrder where
  survivingSpouse : Bool
  householdHead : Bool
  unmarriedPartI : Bool
  alienNeeds871Or877For1Or55 : Bool
  taxableIncomeDefinition : Nat
  deriving Repr,ToJson,DecidableEq
def coherentTitle (v : TitleFacts) :=
  (marry v.status).isSome && v.priorDeath.all (fun q =>
    q.spouse.valid && q.maintenance.paid ≤ q.maintenance.total &&
       (q.remarriedBeforeEnd || !deceasedSpouse q || !Definitions.marriedA (since v.status))) &&
    v.qualifyingPersons.all (fun x => x.homePaid.paid ≤ x.homePaid.total)
def issueTitle (v : TitleFacts) : TitleOrder :=
  let alone := !Definitions.marriedA (since v.status) || Definitions.apartB (since v.status)
  let widow := v.priorDeath.any deceasedSpouse
  ⟨widow,!v.filerNonresidentAlienAnyTime && (alone || v.spouseNonresidentAlienAnyTime) &&
     !widow && v.qualifyingPersons.any Taxable.supportsHead,alone,v.filerNonresidentAlienAnyTime,63⟩
def titleFor (v : TitleFacts) := if coherentTitle v then some (issueTitle v) else none
def TitleRules (v : TitleFacts) (o : TitleOrder) :=
   coherentTitle v ∧
    (o.survivingSpouse ↔ ∃ a ∈ v.priorDeath, WidowTerms a) ∧
    (o.unmarriedPartI ↔ ¬PartFive v.status ∨ LivingApart v.status) ∧
    (o.householdHead ↔ ¬v.filerNonresidentAlienAnyTime ∧
      (o.unmarriedPartI ∨ v.spouseNonresidentAlienAnyTime) ∧ ¬o.survivingSpouse ∧
         ∃ c ∈ v.qualifyingPersons, Taxable.supportsHead c) ∧
    o.alienNeeds871Or877For1Or55 = v.filerNonresidentAlienAnyTime ∧ o.taxableIncomeDefinition = 63
theorem filing_by_definition (v : TitleFacts) (o : TitleOrder) :
    titleFor v = some o ↔ TitleRules v o := by
  let a := issueTitle v
  have w : a.survivingSpouse ↔ ∃ q ∈ v.priorDeath, WidowTerms q := by
    cases d : v.priorDeath <;> simp [a,issueTitle,d,skipping_no_year]
  have m : a.unmarriedPartI ↔ ¬PartFive v.status ∨ LivingApart v.status := by
    obtain ⟨k,j⟩ := two_marriage_rules v.status
    simp [a,issueTitle,←k,←j]
  have t : a.householdHead ↔ ¬v.filerNonresidentAlienAnyTime ∧
      (a.unmarriedPartI ∨ v.spouseNonresidentAlienAnyTime) ∧ ¬a.survivingSpouse ∧
         ∃ c ∈ v.qualifyingPersons, Taxable.supportsHead c := by simp [a,issueTitle,and_assoc]
  have p : a.alienNeeds871Or877For1Or55 = v.filerNonresidentAlienAnyTime := rfl
  have n : a.taxableIncomeDefinition = 63 := rfl
  change (if coherentTitle v then some a else none) = some o ↔ _
  unfold TitleRules; rw [←w,←m]; cases o;cases z : a; split <;> grind
theorem no_head_and_survivor (v : TitleFacts) (o : TitleOrder) (h : titleFor v = some o) :
   ¬(o.householdHead ∧ o.survivingSpouse) := by
  have k := ((filing_by_definition v o).1 h).2.2.2.1
  grind
end TaxLaw.Assess
