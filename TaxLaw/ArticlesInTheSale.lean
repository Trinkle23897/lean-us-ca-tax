import TaxLaw.PropertyPartnerRules
namespace TaxLaw.PropertyPartnerLaw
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

def allSources : List Code :=
 [.payIn,.partnerCost,.distribute,.distributee,.outside,.interestSale,.mixed,.debts,.carve,.oldParagraph]

def AtExit (x : Selling) (ca : Bool) (l : LocalBook) (b : SellerBook) : Prop :=
 let d:=current x l
 let s:=offer ca x l b.paidOut.interestLeft b.inventory
 Gives .distribute (.assets d) (.assets b.paidOut) ∧
 Gives .distributee (.assets d) (.assets b.paidOut) ∧
 Gives .outside (.assets d) (.assets b.paidOut) ∧
 Gives (if ca then .oldParagraph else .mixed) (.goods l.testedInventory) (.goods b.inventory) ∧
 Gives (if ca then .carve else .mixed) (.claim (soldClaim l)) (.claim l.serviceClaimZeroBasis) ∧
 Gives (if ca then .carve else .interestSale) (.sale s) (.sale b.sale) ∧
 (¬ca → Gives .debts (.sale s) (.sale b.sale) ∧ Gives .mixed (.sale s) (.sale b.sale)) ∧
 allIncome b+x.paidIn+l.priorBasisChange+x.sellingExpenses = (x.cashDistribution:Int)+x.proceedsExcludingDebt

theorem book_rules (x : Selling) (ca : Bool) (l : LocalBook) (b : SellerBook) (h:book ca x l=some b) :
  AtExit x ca l b := by
 obtain ⟨_,i,d,c⟩:=(valid_book ..).mp h
 have s:=congrArg SellerBook.sale c
 change b.sale=gain ca (offer ca x l b.paidOut.interestLeft b.inventory) at s
 refine ⟨?_,?_,?_,?_,?_,?_,?_,one_gain _ _ _ _ h⟩
 · rw [entered];exact liftRule Reply.assets d
 · rw [entered];exact liftRule Reply.assets d
 · rw [entered];exact liftRule Reply.assets d
 · cases ca <;> rw [entered] <;> exact liftRule Reply.goods i
 · cases ca <;> rw [entered] <;>rfl
 · cases ca <;> rw [entered,s] <;>rfl
 · intro n
   cases ca
   · constructor <;>rw [entered,s] <;>rfl
   · exact absurd rfl n

def JointExit (x : Selling) (v : TwoSales) :=
 Computed x v ∧
 Gives .payIn (.enter (start x)) (.enter (FirmPartner.invest (start x))) ∧
 Gives .partnerCost (.enter (start x)) (.enter (FirmPartner.invest (start x))) ∧
 Gives .debts (.enter (start x)) (.enter (FirmPartner.invest (start x))) ∧
 AtExit x false x.us v.us ∧ AtExit x true x.ca v.ca ∧
 v.owner.california.worldAGI - v.owner.federal.line.agi = x.us.priorBasisChange-x.ca.priorBasisChange

theorem combined_sale (x : Selling) (v : TwoSales) : sell x=.ok v ↔ JointExit x v := by
 constructor
 · intro h
   have f:=(accounts ..).mp h
   exact ⟨f,(entered ..).mpr rfl,(entered ..).mpr rfl,(entered ..).mpr rfl,
         book_rules _ _ _ _ f.2.1,book_rules _ _ _ _ f.2.2.1,exact_state_difference _ _ h⟩
 · exact fun h=>(accounts ..).mpr h.1
end TaxLaw.PropertyPartnerLaw
