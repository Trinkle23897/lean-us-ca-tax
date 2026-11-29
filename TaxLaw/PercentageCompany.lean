import TaxLaw.PercentageModel
import TaxLaw.Imposition
namespace TaxLaw.Portion
open Lean
open Quoted
open California California.Enterprise

theorem ordinary_federal (u : Corp.Federal) (n : Int) (ok : Imposition.ordinaryCorp u.liability) :
    let r := Corp.federal n u
    let b := r.loss.taxable
    interpret (.percentage ⟨.digits 21 0,""⟩) (some true) (observed 2100 10000 b) =
      component 21 100 b ∧
      Imposition.corporate ⟨u.liability,b⟩ = .imposed (21*b) r.regular ∧
      r.regular = rounded 21 100 b := by
  exact ⟨scalar (by decide) rfl (by decide) rfl,
         Imposition.ordinary_company _ _ ok, Imposition.normal _⟩

theorem ordinary_state (p : Corporation) :
    let r := corporate p
    let ti := r.taxable.toNat
    interpret (.percentage ⟨.digits 884 2,""⟩) (some true) (observed 884 10000 ti) =
      component 884 10000 ti ∧
    interpret (.percentage ⟨.digits 2 0,""⟩) (some true) (observed 200 10000 ti) =
      component 2 100 ti ∧
    r.regular = max (minimum p.status) (↑(rounded (884+if p.financial then 200 else 0) 10000 ti) : Int) ∧
    minimum p.status ≤ r.tax := by
  refine ⟨scalar (by decide) rfl (by decide) rfl,scalar (by decide) rfl (by decide) rfl,
          ?_,franchise_floor p⟩
  have g := StateLiability.schedule_100 p
  have positive : 0 ≤ (corporate p).taxable := by simp only [corporate,pos]; omega
  cases k : p.financial <;> simp only [k,Bool.false_eq_true,↓reduceIte,rounded] at * <;> omega

def minimumBase (m : Int) := (m - pos (40000 - percent (pos (m-150000)) 25)).toNat

theorem minimum_state (fin : Bool) (regularIncome amti : Int) :
    let b := minimumBase amti
    interpret (.percentage ⟨.digits 665 2,""⟩) (some true) (observed 665 10000 b) =
      component 665 10000 b ∧
    interpret (.percentage ⟨.digits 7 0,""⟩) (some true) (observed 665 10000 b) = .review ∧
    companyTMT fin regularIncome amti =
        (rounded 665 10000 b : Nat) + if fin then percent regularIncome 2 else 0 := by
  refine ⟨scalar (by decide) rfl (by decide) rfl,?_,?_⟩
  · rfl
  · simp only [companyTMT,minimumBase,rounded,portion,nearest,pos]; omega
end TaxLaw.Portion
