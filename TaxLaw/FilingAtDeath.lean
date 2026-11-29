import TaxLaw.WholeResidence
import TaxLaw.PersonalFiling
import TaxLaw.Procedure
namespace TaxLaw.Assess
open Lean
open California (Date)
-- Use the earlier statutory date for §2(a)(1)(A) only. It does
-- not set the date of a spouse's actual death under §7703.
structure MissingEntry where
  inMissingStatus6013f3FromCombatService112 : Bool
  inStatusThrough : Date
  deathDetermined37usc556or5usc5566 : Option Date
  terminationDesignated112 : Option Date
  vietnamCombatZone : Bool
  deriving ToJson,FromJson,Repr
def afterCombat (q : MissingEntry) :=
   if q.vietnamCombatZone then none else q.terminationDesignated112.map (fun a => Procedure.months a 24)
def earlierDate : Option Date → Option Date → Option Date
  | some a, some b => if a.stamp ≤ b.stamp then some a else some b
  | a, none => a | none, b => b
def statutoryDate (q : MissingEntry) := earlierDate q.deathDetermined37usc556or5usc5566 (afterCombat q)
def acceptedDate (q : MissingEntry) :=
  (statutoryDate q).filter fun d =>
    q.inMissingStatus6013f3FromCombatService112 && d.stamp ≤ q.inStatusThrough.stamp
theorem death_if_combat (q : MissingEntry) (d : Date) :
  acceptedDate q = some d ↔ statutoryDate q = some d ∧
    q.inMissingStatus6013f3FromCombatService112 ∧ d.stamp ≤ q.inStatusThrough.stamp := by
  cases e : statutoryDate q <;> simp [acceptedDate,Option.filter,e];grind
theorem first_milestone (q : MissingEntry) (d : Date) (atD : acceptedDate q = some d) :
    (some d = q.deathDetermined37usc556or5usc5566 ∨ some d = afterCombat q) ∧
    ∀ p ∈ (q.deathDetermined37usc556or5usc5566.toList ++ (afterCombat q).toList), d.stamp ≤ p.stamp := by
  have h := ((death_if_combat ..).1 atD).1
  cases i : q.deathDetermined37usc556or5usc5566 <;> cases j : afterCombat q <;>
    simp [statutoryDate,earlierDate,i,j] at h ⊢ <;> grind
theorem excluded_zone (q : MissingEntry) (zone : q.vietnamCombatZone) :
    statutoryDate q = q.deathDetermined37usc556or5usc5566 := by
  cases i : q.deathDetermined37usc556or5usc5566 <;> simp [statutoryDate,earlierDate,afterCombat,i,zone]
structure AtTime where
  married : Bool
  decreeOfDivorceOrSeparateMaintenance : Bool
  deriving Repr,ToJson,FromJson
structure Paired where
  atClose : AtTime
  ifDeathThisYearAtDeath : Option AtTime
  separateReturn : Bool
  child152fMainHomeMoreThanHalfYear : Bool
  entitled151OrButFor152e : Bool
  actualCosts : Kin.Cost
  spouseNotMemberLastSixMonths : Bool
  deriving Repr,ToJson,FromJson
def measured (p : Paired) := p.ifDeathThisYearAtDeath.getD p.atClose
def since (p : Paired) : Definitions.Status :=
  ⟨(measured p).married,(measured p).decreeOfDivorceOrSeparateMaintenance,p.separateReturn,
   p.child152fMainHomeMoreThanHalfYear,p.entitled151OrButFor152e,p.actualCosts.total,p.actualCosts.paid,
   p.spouseNotMemberLastSixMonths⟩
def PartFive (p : Paired) := (measured p).married ∧ ¬(measured p).decreeOfDivorceOrSeparateMaintenance
def LivingApart (p : Paired) :=
  PartFive p ∧ p.separateReturn ∧ p.child152fMainHomeMoreThanHalfYear ∧ p.entitled151OrButFor152e ∧
   2*p.actualCosts.paid > p.actualCosts.total ∧ p.spouseNotMemberLastSixMonths
theorem two_marriage_rules (p : Paired) :
    (Definitions.marriedA (since p) ↔ PartFive p) ∧ (Definitions.apartB (since p) ↔ LivingApart p) := by
  simp [PartFive,LivingApart,Definitions.apartB,Definitions.marriedA,since,and_assoc]
structure Married where
  marriedForA : Bool
  deemedUnmarriedForB : Bool
  deriving Repr,DecidableEq,ToJson
def marry (p : Paired) : Option Married :=
  if p.actualCosts.paid ≤ p.actualCosts.total then
    some ⟨Definitions.marriedA (since p),Definitions.apartB (since p)⟩ else none
def MaritalTerms (p : Paired) (v : Married) :=
  p.actualCosts.paid ≤ p.actualCosts.total ∧
   (v.marriedForA ↔ PartFive p) ∧ (v.deemedUnmarriedForB ↔ LivingApart p)
theorem status_by_reference (p : Paired) (y : Married) :
  marry p = some y ↔ MaritalTerms p y := by
  unfold marry MaritalTerms
  obtain ⟨l,r⟩ := two_marriage_rules p
  cases y;split <;> grind
end TaxLaw.Assess
