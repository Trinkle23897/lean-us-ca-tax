import TaxLaw.InheritanceRules
namespace TaxLaw.RealLaw
open Lean
def moveCodes := [Code.residenceMove,.home,.stateHome,.paid,.denied,.deductible,.omitted,.disposition,.acquiredCost]
def saleCodes := [Code.disposition,.acquiredCost,.paid,.companySale,.companyAcquisition,.companyShare]
def SettledUnder (x : Payment) (n : Nat) :=
    Gives .disposition (.consideration x) (.consideration n) ∧
    Gives .acquiredCost (.consideration x) (.consideration n)
def UnderPart11 (x : Payment) (n : Nat) :=
    Gives .companySale (.consideration x) (.consideration n) ∧
    Gives .companyAcquisition (.consideration x) (.consideration n)
-- The rules agree on the same facts under their respective domains.
-- The Part 11 formulas do not elect individual treatment for a company.
theorem two_provisions (x : Payment) (v : Nat) (ok : settlement false x = some v) :
  SettledUnder x v ∧ UnderPart11 x v := by
  have h := (agreed_consideration true x v).mpr ((agreed_consideration false x v).mp ok)
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> rw [entered]
  · exact liftRule Reply.consideration ok
  · exact liftRule Reply.consideration h
  · exact liftRule Reply.consideration ok
  · exact liftRule Reply.consideration h
theorem division_on_both_returns (x : SALT.Transfer) (p : Portion) (ok : prorate x = some p) :
    Gives .paid (.taxShare x) (.taxShare p) ∧ Gives .companyShare (.taxShare x) (.taxShare p) := by
  constructor <;> rw [entered] <;> exact liftRule Reply.taxShare ok
def SaleAndReplacement (x : Mover) (v : ClosingReport) :=
  let t := x.sharedYear
  let p := v.cashAllocation
  Gives .residenceMove (.newBase x.move) (.newBase v.transferredBase) ∧
  Gives .home (.exclusion (listedSale x)) (.exclusion v.saleUS) ∧
  Gives .stateHome (.exclusion (listedSale x)) (.exclusion v.saleCA) ∧
  Gives .paid (.taxShare t) (.taxShare p) ∧ Gives .deductible (.taxShare t) (.taxShare p) ∧
  Gives .denied (.otherTax t) (.otherTax (p.deniedHere,p.denominator)) ∧
  Gives .paid (.cap (column x v.agi)) (.cap v.capAnd5e) ∧
  Gives .omitted (.stateColumn (beforeClosing x)) (.stateColumn p.dollarsRounded) ∧
  (∀ reimb, reimb*p.denominator = p.deniedHere →
     SettledUnder (reimbursed x reimb) x.sale.grossProceeds) ∧ Observed x v
theorem both_after_closing (x : Mover) (v : ClosingReport) (ok : sellAndMove x = .ok v) :
    SaleAndReplacement x v := by
  have m := deduction_and_move _ _ ok
  obtain ⟨a,p,u,c,s,h,d,_⟩ := deduction_and_move _ _ ok
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,m⟩
  · rw [entered]; exact liftRule Reply.newBase a
  · rw [entered]; exact liftRule Reply.exclusion u
  · rw [entered]; exact liftRule Reply.exclusion c
  · exact (division_on_both_returns _ _ p).1
  · rw [entered]; exact liftRule Reply.taxShare p
  · rw [entered]; exact liftRule Reply.otherTax (closing_counts_once _ _ p).1
  · rw [entered]; exact liftRule Reply.cap (congrArg some d)
  · rw [entered]; exact liftRule Reply.stateColumn (congrArg some (s.trans h))
  · intro n e
    exact (two_provisions _ _ ((both_at_closing x n v ok e).2 false)).1
end TaxLaw.RealLaw
