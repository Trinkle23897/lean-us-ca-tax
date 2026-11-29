import TaxLaw.AnnualInterestAllowances
import TaxLaw.BusinessExpenses
namespace TaxLaw.AnnualTaxLaw
open Lean
open Expense
deriving instance Repr, FromJson, ToJson for Contract

/-- Total consolidated assets under §5365 measured at the close
    of the tax year. In California Article 9 is inapplicable. -/
structure Assessment where
  consolidatedAtClose : Nat
  is1817bPremium : Bool
  amount : Nat
  deriving Repr, ToJson, FromJson

structure Portion where
  over10bnCappedAt40bn : Nat
  disallowedWholeDollars : Nat
  excludesArticle9 : Bool
  deriving Repr, ToJson, DecidableEq

def fdicAssessment (ca : Bool) (x : Assessment) : Portion :=
  if !x.is1817bPremium then ⟨0,0,ca⟩ else
  ⟨min 40000000000 (x.consolidatedAtClose-10000000000),fdic x.consolidatedAtClose x.amount,ca⟩

theorem proportion_of_consolidated_assets (ca : Bool) (x : Assessment) (r : Portion) :
    some (fdicAssessment ca x)=some r ↔
      let a := x.consolidatedAtClose
      let p := x.amount
      Rules.Clauses (x.is1817bPremium ∧ a>10000000000) (a≥50000000000)
       ⟨0,0,ca⟩
       ⟨a-10000000000,min p (((a-10000000000)*p+20000000000)/40000000000),ca⟩
       ⟨40000000000,p,ca⟩ r := by
  simp only [fdicAssessment,Rules.Clauses,fdic,Option.some.injEq]
  generalize ((x.consolidatedAtClose-10000000000)*x.amount+20000000000)/40000000000=q
  cases x.is1817bPremium <;> simp <;> grind

structure Officer where
  startYear : Nat
  chiefOrActingAnyPart : Bool
  oneOfTopThreeSubjectOrWouldBeSubject : Bool
  everCoveredABHereOrPredecessorSince2017 : Bool
  oneOfFiveAdditional : Bool
  deriving Repr, ToJson, FromJson

def officer (caIndividual : Bool) (x : Officer) :=
   x.chiefOrActingAnyPart || x.oneOfTopThreeSubjectOrWouldBeSubject ||
     x.everCoveredABHereOrPredecessorSince2017 ||
      (x.startYear>2026 && !caIndividual && x.oneOfFiveAdditional)

theorem past_officer_or_new_top_five (ca : Bool) (x : Officer) (v : Bool) :
    some (officer ca x) = some v ↔ (v=true ↔ x.chiefOrActingAnyPart ∨
      x.oneOfTopThreeSubjectOrWouldBeSubject ∨ x.everCoveredABHereOrPredecessorSince2017 ∨
      (x.oneOfFiveAdditional ∧ x.startYear≥2027 ∧ ¬ca)) := by
  simp [officer];grind

def writtenPay (ca : Bool) (x : Contract) := (protectedContract ca x, disallowedPay ca x)

theorem binding_on_cutoff (ca : Bool) (x : Contract) (r : Bool × Nat) :
    some (writtenPay ca x) = some r ↔
     (r.1=true ↔ ¬x.materiallyChangedSinceCutoff ∧
        ∃ start, x.writtenBindingFrom=some start ∧ start≤(if ca then 20190331 else 20171102)) ∧
     (r.1 → r.2=min x.compensation x.deductibleSubjectToCeilingUnderOldLaw-1000000) ∧
     (¬r.1 → r.2=if x.otherwiseCovered162m2025 then x.compensation-1000000 else 0) := by
   obtain ⟨p,n⟩ := r
   unfold writtenPay disallowedPay protectedContract
   cases x.writtenBindingFrom <;> cases p <;> simp <;> grind

def bankPayment (assets : Nat) : Assessment := ⟨assets,true,21000⟩
def contractEnd : Contract := ⟨some 20190331,false,true,750000,1950000⟩
def additionalFive : Officer := ⟨2027,false,false,false,true⟩
end TaxLaw.AnnualTaxLaw
