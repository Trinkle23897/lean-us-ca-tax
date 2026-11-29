import TaxLaw.BondRules
namespace TaxLaw.BondLaw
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
def privateCodes := [Code.programs,.charities,.volume,.common,.investment,.reporting,.provisions,
 .exemptions,.expensesCA,.adjustments,.adjustmentsCA,.expensesCorp,.offsetsCA]
def recognizes (z : File) (v : Bool) : Prop := match z with
 | .charitable k=>Gives .charities (.nonprofit k) (.nonprofit v)
 | .industrial k=>Gives .programs (.factory k) (.factory v)
 | .loans k=>Gives .programs (.education k) (.education v)
 | .redevelopment k=>Gives .programs (.redevelopment k) (.redevelopment v)
theorem check_instrument (x : File) (q : Bool) (ok : x.decision=some q) : recognizes x q := by
 cases x <;>simp only [recognizes,entered] <;>exact liftRule _ ok
def issuerFor (b : Alt.Bond) : Coupon.Issuer :=
 .subdivision (if b.caOrLocalCA then .california else .otherState)
def stateQuestion (b : Alt.Bond) : Coupon.StateQuestion :=
 ⟨issuerFor b,b.strips,false,false,false,100*b.interest,.unresolved,none⟩
def FederalClaim (b : Alt.Bond) :=
 ProtectedLaw.Gives .municipal (.issued (issuerFor b,b)) (.issued b.interest) ↔ Alt.exempt103 b
theorem for_government (b : Alt.Bond) (j : b.stateLocalDebt) : FederalClaim b := by
 rw [FederalClaim,ProtectedLaw.entered]
 change (ProtectedLaw.directDebt (issuerFor b,b)).map ProtectedLaw.Reply.issued =
      some (.issued b.interest) ↔ _
 have h:Coupon.municipal (issuerFor b) b=some (Alt.exempt103 b):=by
   simp [issuerFor,Coupon.municipal,Coupon.place,Alt.exempt103,Alt.bars103,Alt.privateQualified,j]
 simp [ProtectedLaw.directDebt,h]
def StateClaim (b : Alt.Bond) :=
 ProtectedLaw.Gives .issuer (.security (stateQuestion b))
  (.security (if b.caOrLocalCA then .exemptInterest else .otherBasisRequired))
theorem no_stripping (b : Alt.Bond) (k : ¬b.strips) : StateClaim b := by
 rw [StateClaim,ProtectedLaw.entered]
 have a:some (ProtectedLaw.stateDebt (stateQuestion b)) =
    some (if b.caOrLocalCA then .exemptInterest else .otherBasisRequired) := by
   apply (ProtectedLaw.local_issue _ _).mpr
   cases h:b.caOrLocalCA <;>simp [stateQuestion,issuerFor,Coupon.place,k,h]
 exact ProtectedLaw.liftRule _ a
end TaxLaw.BondLaw
