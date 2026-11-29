import TaxLaw.ClaimRules
namespace TaxLaw.ParentLaw
open Lean
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence (ask c q) = .effect v
theorem entered (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).result = some v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,library,ByText.Group.program,(findRule c q).correct v]
theorem liftRule {α : Type} (ctor : α → Reply) {v : α} {r : Option α}
   (ok : r = some v) : r.map ctor = some (ctor v) := by rw [ok];rfl

def Allocation (c : Calendar) (b : Bool) (s : Statement) : Prop :=
  let here := residentChild c b
  let q := principal c b
  let r := transferInput c
  let a := childFacts c b
  Gives .family (.member q) (.member (here,false)) ∧
  Gives .stateFamily (.member q) (.member (here,false)) ∧
  Gives .family (.transfer r) (.transfer (relinquished c)) ∧
  Gives .stateFamily (.transfer r) (.transfer (relinquished c)) ∧
  Gives .family (.claimant ⟨c,b⟩) (.claimant s.dependent) ∧
  Gives .stateFamily (.claimant ⟨c,b⟩) (.claimant s.dependent) ∧
  Gives .exemptions (.referenceAmount s.dependent) (.referenceAmount (0,5200,s.dependent)) ∧
  Gives .childTax (.identification a) (.identification (s.ids.for24,s.ids.forODC)) ∧
  Gives .workerTax (.identification a) (.identification (s.ids.eligibleChild32,s.ids.countsInFederalTable)) ∧
  Gives .earnedCA (.identification a) (.identification (s.ids.countsInStateTable,s.ids.youngInState)) ∧
  Gives .beforeCare (.custody ⟨c,b⟩) (.custody here) ∧
  Gives .childCare (.custody ⟨c,b⟩) (.custody here)
theorem each_claim (x : FamilyYear) (b : Bool) (h : proven x.family) :
  Allocation x.family b (forSide x b) := by
  let c := x.family
  have q := child_before_release c b h
  have d : allowedDependent ⟨c,b⟩ = some (claims c b) := by simp [allowedDependent,c,h]
  have m : testCustody ⟨c,b⟩ = some (residentChild c b) := by simp [testCustody,c,h]
  have n (k : Purpose) : forCredit k (childFacts c b) = some (pair k (assignedRoles c b)) := by
     simp [forCredit,consistent_id c b h]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [entered]
  · exact liftRule Reply.member q
  · exact liftRule Reply.member q
  · rfl
  · rfl
  · exact liftRule Reply.claimant d
  · exact liftRule Reply.claimant d
  · rfl
  · exact liftRule Reply.identification (n .child)
  · exact liftRule Reply.identification (n .federalEarned)
  · exact liftRule Reply.identification (n .californiaEarned)
  · exact liftRule Reply.custody m
  · exact liftRule Reply.custody m

def CommonMedical (c : Calendar) (v : Bool) : Prop :=
  ∀ law ∈ [Code.family,.medicine,.discount,.accident], Gives law (.sharedMedical (forBoth c)) (.sharedMedical v)
theorem both_after_divorce (c : Calendar) (ok : proven c) :
   CommonMedical c (c.first.childSupport+c.second.childSupport > c.unrelatedSupport) := by
  intro law found
  rw [entered]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl <;> exact liftRule Reply.sharedMedical (health_after_decree c ok)
end TaxLaw.ParentLaw
