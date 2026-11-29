import TaxLaw.MembersRules
namespace TaxLaw.MembersLaw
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
def firmCodes : List Code :=
  [.liabilityUS,.report,.distribution,.threeLevy,.liability,.grossFee,.oldEntity,.oldEligible,
     .oldPayment,.oldCredit,.livesHere,.livesAway,.paidByEntity]
def pastCodes : List Code := [.formerLP,.formerLLC,.formerLLP,.formerOwners,.formerCredit]

def NoReduction (x : NewRegistrant) :=
  Gives .formerLP (.first x) (.first 800) ∧ Gives .formerLLC (.first x) (.first 800) ∧
  Gives .formerLLP (.first x) (.first 800) ∧ Gives .limited (.first x) (.first 800) ∧
  Gives .liability (.first x) (.first 800) ∧ Gives .professional (.first x) (.first 800)
theorem oldAndNewLLC (x : NewRegistrant) (y : x.yearBegan=2025) : NoReduction x := by
  have t : ∀ n, (some (firstPrivilege n x)).map Reply.first=some (.first 800) := by
    intro n;rw [no_first_year_discount_in_2025 _ _ y];rfl
  unfold NoReduction
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rw [entered]
  all_goals first | exact t false | exact t true

def halfItem (u : Nat) : Item := ⟨⟨5000,some 5000,true⟩,.ordinary,2*(u:Int)⟩
def halfAnswer (u : Nat) : Assigned := ⟨5000,u,.ordinary,false⟩
theorem full_share (u : Nat) : itemRoll (halfItem u) = some (halfAnswer u) := by
  simp [itemRoll,numbers,halfItem,halfAnswer,FirmPartner.allocated,FirmPartner.portion,
    California.portion,California.nearest]
  omega

def ChargedHere (x : TwoMembers) (b : EntityBook) :=
  let e := paidPeriod x b.datedPayments
  Gives .liabilityUS (.bear ordinaryFirm) (.bear (0,true)) ∧
  Gives .report (.assign (halfItem b.federalOrdinaryEach)) (.assign (halfAnswer b.federalOrdinaryEach)) ∧
  Gives .distribution (.assign (halfItem b.stateOrdinaryEach)) (.assign (halfAnswer b.stateOrdinaryEach)) ∧
  Gives .threeLevy (.bill (company x)) (.bill b.operating) ∧
  Gives .formerLLC (.bill (company x)) (.bill b.operating) ∧
  Gives .liability (.bill (company x)) (.bill b.operating) ∧
  Gives .grossFee (.bill (company x)) (.bill b.operating) ∧
  Gives .oldEligible (.group e.facts) (.group true) ∧
  Gives .oldEntity (.year e) (.year b.election) ∧ Gives .oldPayment (.year e) (.year b.election) ∧
  Gives .oldCredit (.year e) (.year b.election)

theorem ordinary_under_both (x : TwoMembers) (b : EntityBook) (ok : books x=.ok b) :
    ChargedHere x b := by
  obtain ⟨_,l,_,e,_⟩ := entity_entries _ _ ok
  have g : classOfEntity (paidPeriod x b.datedPayments).facts = true := by
    simp [classOfEntity,StateOwner.qualifyingEntity,PassThrough.entityEligible,paidPeriod,requested,namedShare]
  have v : accountFirm none (company x)=some b.operating := by
    exact l
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [entered] <;> simp only [findRule,ByText.fromRule]
  · rfl
  · exact liftRule Reply.assign (full_share _)
  · exact liftRule Reply.assign (full_share _)
  · exact liftRule Reply.bill v
  · exact liftRule Reply.bill l
  · exact liftRule Reply.bill l
  · exact liftRule Reply.bill l
  · exact liftRule Reply.group (congrArg some g)
  · exact liftRule Reply.year e
  · exact liftRule Reply.year e
  · exact liftRule Reply.year e
end TaxLaw.MembersLaw
