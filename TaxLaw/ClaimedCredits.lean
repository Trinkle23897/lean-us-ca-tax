import TaxLaw.TwoTables
namespace TaxLaw.ParentLaw
open Lean
def FederalCredits (x : FamilyYear) (b : Bool) (s : Statement) :=
   let p := s.assessedTax.us
   Gives .beforeCare (.careAmount (listedCosts x b)) (.careAmount s.federalCareBeforeLimit) ∧
   p.careCredit = TaxCode.Individual.D.used p.regular s.federalCareBeforeLimit ∧
   Gives .childTax (.benefit (childFor x b)) (.benefit (p.childOrOther,p.additionalChild)) ∧
   Gives .workerTax (.tableCredit (separateWork x b)) (.tableCredit p.work) ∧
   p.net = p.regular-p.careCredit-p.childOrOther-p.additionalChild-p.work
theorem invoice_on_either (x : FamilyYear) (b ca : Bool) (h : ordinaryYear x) :
   tentativeCare ca (listedCosts x b) = some (bothCare ca x b) := by
   simp [bothCare,tentativeCare,(cost_without_benefit ca x b h).1]
theorem credits_in_1040 (x : FamilyYear) (b : Bool) (h : ordinaryYear x) :
  FederalCredits x b (forSide x b) := by
  have t : allowedWork (separateWork x b) = some (workAmount (separateWork x b)) := by
     simp [allowedWork,separateWork,table_count_guard]
  dsimp only [FederalCredits,forSide,assessed,payFederal,careUsed]
  refine ⟨?_,rfl,?_,?_,rfl⟩ <;> rw [entered]
  · exact liftRule Reply.careAmount (invoice_on_either x b false h)
  · exact liftRule Reply.benefit (no_mixed_credit x b)
  · exact liftRule Reply.tableCredit t

def StateCredits (x : FamilyYear) (b : Bool) (s : Statement) :=
   let p := s.assessedTax.ca
   let ex := exemptFor x.family b (income x b)
   let r := separateCA x b
   let g := if s.dependent then (628:Int) else 153
   Gives .perUnit (.units ex) (.units g) ∧ Gives .phased (.units ex) (.units g) ∧
   p.exemptionUsed = min p.regular g ∧
   Gives .childCare (.careAmount (listedCosts x b)) (.careAmount s.stateCareBeforeLimit) ∧
   Gives .joint (.home (homeAt x b)) (.home (s.stateFamilyGround,caFamily x b)) ∧
   (∃ v, Gives .stateOrder (.order (roomCA x b)) (.order v) ∧
      p.careCredit = (v.service:Int) ∧ p.familyCredit = (v.family:Int)) ∧
   Gives .earnedCA (.stateTable r) (.stateTable p.work) ∧
   Gives .youthCA (.stateTable r) (.stateTable p.young) ∧
   p.net = p.regular-p.exemptionUsed-p.careCredit-p.familyCredit-p.work-p.young
theorem legal_claim (c : Calendar) (b : Bool) (k : Nat) (h : proven c) :
    validHome (legalHome c b k) := by
   cases b <;> simp [validHome,legalHome,days,adult,parentCost] <;> grind [proven]
theorem credits_in_540 (x : FamilyYear) (b : Bool) (h : ordinaryYear x) :
    StateCredits x b (forSide x b) := by
  obtain ⟨_,ok,limit⟩ := split_check x b h
  have q := exemption_for_family x.family b _ limit
  have y : credit170 (homeAt x b) = some (choice (homeAt x b),caFamily x b) := by
     simp [credit170,homeAt,caFamily,legal_claim _ _ _ ok]
  have w (u : Column) : readState u (separateCA x b) = some (column u (enteredCA (separateCA x b))) := by
    simp [readState,separateCA,eligible_count]
  have t := ((shall_exhaust_in_order (roomCA x b) (orderNonref (roomCA x b))).mp rfl).1
  refine ⟨?_,?_,?_,?_,?_,⟨orderNonref (roomCA x b),?_,rfl,rfl⟩,?_,?_,?_⟩ <;> try rw [entered]
  · exact liftRule Reply.units (congrArg some q)
  · exact liftRule Reply.units (congrArg some q)
  · dsimp only [forSide,assessed,payState,california35];rw [q]
    by_cases yes : claims x.family b <;> simp [yes] <;> omega
  · exact liftRule Reply.careAmount (invoice_on_either x b true h)
  · exact liftRule Reply.home y
  · rfl
  · exact liftRule Reply.stateTable (w .earned)
  · exact liftRule Reply.stateTable (w .young)
  · have cap : (roomCA x b).afterExemption = california35 x b := rfl
    dsimp only [forSide,assessed,payState]
    omega
end TaxLaw.ParentLaw
