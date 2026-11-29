import TaxLaw.AnnualPersonalRates
namespace TaxLaw.ParentLaw
open Lean
open Assess
-- All non-household eligibility premises are those of Calendar.
def declarant (c : Calendar) (b : Bool) : TitleFacts :=
 let a := (adult c b).home
 let p := residentChild c b
 ⟨⟨⟨false,true⟩,none,true,p,p,a,true⟩,none,false,false,[⟨a,p,false,p,false,false,false⟩]⟩
def entitled (c : Calendar) (b : Bool) : TitleOrder :=
  ⟨false,onlyHead c b,true,false,63⟩
theorem classification_both (c : Calendar) (b : Bool) (ok : proven c) :
    let t := declarant c b
    Gives .titleTest (.title t) (.title (entitled c b)) ∧
    Gives .adoptHead (.headCA t false) (.head ⟨onlyHead c b,true⟩) ∧
    Gives .marriedTest (.pair t.status) (.married ⟨false,false⟩) ∧
    Gives .adoptMarried (.pairCA t.status false) (.married ⟨false,false⟩) := by
  have valid : (adult c b).home.paid ≤ (adult c b).home.total := by
     cases b <;> simp [adult] <;> grind [proven]
  have m : marry (declarant c b).status = some ⟨false,false⟩ := by
     simp [marry,declarant,since,measured,Definitions.marriedA,Definitions.apartB,valid]
  have t : titleFor (declarant c b) = some (entitled c b) := by
    simp only [titleFor,coherentTitle,m]
    simp [entitled,declarant,issueTitle,since,measured,Definitions.marriedA,
          Definitions.apartB,onlyHead,Taxable.supportsHead,valid,Bool.and_comm]
  have s : sameHead (declarant c b) false = some ⟨onlyHead c b,true⟩ := by
     simp [sameHead,asAdopted,t,entitled]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> rw [accepted]
  · exact ⟨_,(filing_by_definition _ _).mp t,rfl⟩
  · exact ⟨_,(meaning_for_state _ _ _).mp s,rfl⟩
  · exact ⟨_,(status_by_reference _ _).mp m,rfl⟩
  · exact ⟨_,⟨by decide,(status_by_reference _ _).mp m⟩,rfl⟩

theorem state_credit_boundary (c : Calendar) (b : Bool) (k : Nat) :
   choice (legalHome c b k) = .jointCustody ↔
     c.arrangementUnderOrder ∧ Kin.maintains (adult c b).home ∧
       146 ≤ days c b ∧ days c b ≤ 182 := by
  rw [allowed_ground]
  simp [Ground,paysForHouse,permittedChild,legalHome,fileAs,onlyHead,residentChild,Kin.maintains]
  grind
theorem not_both_households (c : Calendar) :
   ¬ (onlyHead c true ∧ onlyHead c false) ∧
   ¬ (choice (legalHome c true 0) = .jointCustody ∧ choice (legalHome c false 0) = .jointCustody) := by
  simp [state_credit_boundary,onlyHead,residentChild,days];omega
end TaxLaw.ParentLaw
