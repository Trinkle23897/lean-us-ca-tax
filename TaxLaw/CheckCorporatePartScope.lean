import TaxLaw.CheckCorporatePartDefinitions
import TaxLaw.CheckCorporateCaliforniaCharge

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open Conform (PriorLaw)
open California (Date)

structure BooksPeriod where
  start : Date
  finish : Date
  deriving Repr, ToJson, FromJson

def monthNumber (d : Date) := 12*d.year + d.month

def corporateFiscal (p : BooksPeriod) :=
  if p.start.valid && p.finish.valid && p.start.stamp ≤ p.finish.stamp
    then some (Conform.fiscal true ⟨monthNumber p.finish - monthNumber p.start + 1, p.finish⟩)
    else none

theorem ends_with_month (p : BooksPeriod) (b : Bool) :
    corporateFiscal p = some b ↔ p.start.valid ∧ p.finish.valid ∧ p.start.stamp ≤ p.finish.stamp ∧
      (b = true ↔ p.finish.month ≠ 12 ∧ ¬{p.finish with day := p.finish.day+1}.valid ∧
       monthNumber p.finish < monthNumber p.start + 12) := by
  simp [corporateFiscal,Conform.fiscal,Conform.closes]
  grind

def fiscalBooks := established "核实账期起讫日及先后次序" ends_with_month
  ⟨⟨2025,6,25⟩, ⟨2025,6,30⟩⟩

theorem fiscal_limit :
    corporateFiscal ⟨⟨2024,8,1⟩,⟨2025,7,31⟩⟩ = some true ∧
    corporateFiscal ⟨⟨2024,7,31⟩,⟨2025,7,31⟩⟩ = some false ∧
    corporateFiscal ⟨⟨2025,1,1⟩,⟨2025,12,31⟩⟩ = some false := by decide +kernel

/-- An independently adjudicated set of liabilities can include other
    chapters. An active trading or source-income file derives membership
    without assuming a positive tax balance. -/
inductive PersonAssessment where
  | current (year : CaliforniaYear)
  | otherChapterAssessments (statutoryLiabilities : List Conform.TaxPart)
  deriving Repr, ToJson, FromJson

def coveredChapter (x : CaliforniaYear) :=
  measuredFranchise x || measuredIncome x || coveredExit x ||
    (exposed x.minimum && !shortDormant x.minimum.contact)

def underPart : PersonAssessment → Option Bool
  | .current x => if taxRecords x then some (coveredChapter x) else none
  | .otherChapterAssessments s => some (s.any Conform.companyChapters)

def WithLevy : PersonAssessment → Bool → Prop
  | .current x, v => taxRecords x ∧ (v = true ↔ UnderThree x ∨ UnderTwo x ∨ Dissolution x ∨
       (Exposure x.minimum ∧ ¬Dormant x.minimum.contact))
  | .otherChapterAssessments s, v => v = true ↔ .ch2 ∈ s ∨ .ch2_5 ∈ s ∨ .ch3 ∈ s

theorem subject_in_list (q : PersonAssessment) (v : Bool) : underPart q = some v ↔ WithLevy q v := by
  cases q with
  | current x =>
    simp [WithLevy,underPart,coveredChapter,← (change_year x).1,← (change_year x).2,
      ← exit_charge,← state_link,← no_business_for_fifteen_days]
    grind
  | otherChapterAssessments xs =>
    rw [underPart,WithLevy,Option.some.injEq,Bool.eq_iff_iff]
    simp [Conform.companyChapters]
    grind

def personWithTax := established chapterGaps subject_in_list (.current fromOutside)

def timingClear (q : ConstructionLaw.Repeal) :=
  q.arose.valid && q.repealed.valid && (q.arose.stamp != q.repealed.stamp || q.occurredFirstSameDay.isSome)

def repealGap := "核实废止及权利义务等发生的日期，同日须知先后"
def remainsEnforceable (q : ConstructionLaw.Repeal) :=
  requireFacts (timingClear q) repealGap (withinScope (ConstructionLaw.survives q))

def EnforceDespiteRepeal (q : ConstructionLaw.Repeal) (y : Outcome Bool) :=
  Supported (q.arose.valid ∧ q.repealed.valid ∧
      (q.arose.stamp = q.repealed.stamp → q.occurredFirstSameDay ≠ none)) repealGap
    (ScopeOf (fun v => q.arose.valid ∧ q.repealed.valid ∧ v = true ∧
     (q.arose.stamp < q.repealed.stamp ∨
      (q.arose.stamp = q.repealed.stamp ∧ q.occurredFirstSameDay = some true))) y) y

theorem enforcement_survives (q : ConstructionLaw.Repeal) (y : Outcome Bool) :
    remainsEnforceable q = y ↔ EnforceDespiteRepeal q y := by
  apply supported
  · cases h:q.occurredFirstSameDay <;> simp [timingClear,h,and_assoc]
  · exact within_scope ConstructionLaw.enforce_as_before _ _

def repealAndEnforcement := rule EnforceDespiteRepeal remainsEnforceable enforcement_survives
   ⟨.right,⟨2025,9,1⟩,⟨2025,9,1⟩,some true⟩

theorem same_day_sequence :
    let x : ConstructionLaw.Repeal := ⟨.civilSuit,⟨2025,9,1⟩,⟨2025,9,1⟩,none⟩
    remainsEnforceable x = .needs repealGap ∧
    remainsEnforceable {x with occurredFirstSameDay := some false} = .outside := by decide +kernel
end TaxLaw.CheckCorporate
