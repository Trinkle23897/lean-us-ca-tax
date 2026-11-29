import TaxLaw.ChangesToEmployeeOptions
namespace TaxLaw.MinimumLaw
open Lean
open California (Date)

inductive Distribution where
  | s305 | s354 | s355 | s356 | s1036 | s1031relating1036 | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure OptionDates where
  grantIgnoringShareholderApproval : Date
  approval : Date
  exercise : Date
  successiveDistributionsWithRespectToTheTransferredStock : List Distribution
  deriving Repr, ToJson, FromJson

def datesOK (q : OptionDates) :=
  q.grantIgnoringShareholderApproval.valid && q.approval.valid && q.exercise.valid &&
  q.grantIgnoringShareholderApproval.stamp ≤ q.exercise.stamp

def originalDates (q : OptionDates) : Option (Date × Date) :=
  if datesOK q && q.successiveDistributionsWithRespectToTheTransferredStock.all (· != .other)
  then some (q.grantIgnoringShareholderApproval, q.exercise) else none

def coveredDistributions : List Distribution := [.s305,.s354,.s355,.s356,.s1036,.s1031relating1036]

theorem series_and_approval (q : OptionDates) (v : Date × Date) :
    originalDates q = some v ↔ datesOK q ∧
    (∀ d ∈ q.successiveDistributionsWithRespectToTheTransferredStock, d ∈ coveredDistributions) ∧
    v = (q.grantIgnoringShareholderApproval, q.exercise) := by
  have permitted (d : Distribution) : (d != .other) = true ↔ d ∈ coveredDistributions := by
    cases d <;> decide +kernel
  simp only [originalDates,Bool.and_eq_true,List.all_eq_true,permitted]
  grind

inductive AddedTerm where
  | payWithGrantingCompanyStock | cashAtExercise | property83 | otherProperty
  | consistentCondition | inconsistentCondition
  deriving DecidableEq, Repr, ToJson, FromJson

/-- False means the particular protection in §422(c)(4) cannot
    establish preservation. Other law may be relevant. -/
def additionalTerms (q : Bool × List AddedTerm) :=
  q.1 && q.2.all (fun t => t != .otherProperty && t != .inconsistentCondition)

theorem permitted_terms (q : Bool × List AddedTerm) (v : Bool) :
    some (additionalTerms q) = some v ↔
    (v = true ↔ q.1 ∧ ∀ t ∈ q.2, t ∈ [AddedTerm.payWithGrantingCompanyStock,
                                .cashAtExercise, .property83, .consistentCondition]) := by
  have allowed (t : AddedTerm) : (t != .otherProperty && t != .inconsistentCondition) = true ↔
      t ∈ [AddedTerm.payWithGrantingCompanyStock,.cashAtExercise,.property83,.consistentCondition] := by
    cases t <;> decide +kernel
  rw [Option.some.injEq,Bool.eq_iff_iff]
  simp only [additionalTerms, Bool.and_eq_true,List.all_eq_true,allowed]
  grind

def keptDates : OptionDates :=
  ⟨⟨2022,2,1⟩,⟨2022,8,9⟩,⟨2023,4,30⟩,[.s305,.s355,.s1036]⟩
end TaxLaw.MinimumLaw
