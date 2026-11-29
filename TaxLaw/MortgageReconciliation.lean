import TaxLaw.DeferredProceeds
namespace TaxLaw.ExclusionLaw
open Lean
open Cancellation
theorem successfulStep {α β : Type} {a : Except String α} {g : α → Except String β} {x : β}
    (k : a.bind g = .ok x) : ∃ v, a = .ok v ∧ g v = .ok x := by
 cases a with
 | error e => contradiction
 | ok y => exact ⟨y,rfl,k⟩

def updatedDebt (x : Request) (us ca : Impact) : Personal.Input :=
 let r := x.personal
 let s := r.base.california
 let h := {r.base.household with otherIncome := us.finding.taxable}
 let cfg := Personal.supportAdjustment s.adjustments ((ca.finding.taxable:Int)-us.finding.taxable)
 {r with base:={r.base with household:=h,california:={s with adjustments:=cfg}}}
theorem debt_pair (x : Request) (v : Total) (h : complete x=.ok v) :
  ¬x.ledger.debt.cCorporation ∧
  impact x.ledger false=.ok v.federal ∧ impact x.ledger true=.ok v.state ∧
  Personal.calculate (updatedDebt x v.federal v.state)=.ok v.owner := by
 unfold complete at h
 dsimp only at h
 split at h
 · contradiction
 rename_i k
 obtain ⟨u,hu,h⟩:=successfulStep h
 obtain ⟨c,hc,h⟩:=successfulStep h
 obtain ⟨t,ht,h⟩:=successfulStep h
 cases Except.ok.inj h
 refine ⟨?_,hu,hc,ht⟩
 simp at k
 grind

def balanceAfter (x : Cancellation.Cancellation) (ca : Bool) (r : Impact) : Reduction :=
 ⟨r.finding.reducing,true,(if ca then x.ca else x.us).attributes⟩

theorem discharge_account (x : Cancellation.Cancellation) (ca : Bool) (r : Impact)
   (h : impact x ca=.ok r) :
   accounts ca x.debt.cCorporation x.debt=some r.finding ∧
   losses ca (balanceAfter x ca r)=some (r.ledger,r.creditReductions?) ∧
   ∃ n, retainedBasis x.debt=.ok n ∧ r.homeReduction=min n r.finding.qualifiedHome := by
 unfold impact at h
 dsimp only at h
 split at h
 · contradiction
 rename_i b
 obtain ⟨n,hn,h⟩:=successfulStep h
 let book := if ca then x.ca else x.us
 let fail := !established (determine ca x.debt).reducing book.attributes book.basis
          (if court x.debt then .bankruptcy else .insolvency) ||
          (ca && book.attributes.foreign != 0)
 change (if fail then _ else _) = _ at h
 by_cases t : fail=true
 · rw [ite_eq_left t] at h; contradiction
 rw [ite_eq_right t] at h
 cases Except.ok.inj h
 refine ⟨?_,?_,n,hn,rfl⟩
 · simp [possibleDebt,accounts] at *
   grind
 · simp [losses,balanceAfter,fail,book,established] at t ⊢
   grind

def retainedHome (electInsolvency : Bool) : Request :=
 let homeLoan := Mortgage.mk 700000 700000 true false electInsolvency 720000
 let debt := Facts.mk 2025 true false false 715000 705000 50000 0 false false (.residence homeLoan)
 let afterHome := fun (n : Nat) =>
   Book.mk {eligibleBasisAfterElection:=n-665000} ⟨n,665000,0,n-5000⟩
 let us := afterHome (if electInsolvency then 725000 else 675000)
 let ca := afterHome 725000
 ⟨Cases.baseline,⟨debt,us,ca,true⟩⟩
def retainedFigures (electInsolvency : Bool) := (complete (retainedHome electInsolvency)).toOption.map fun r =>
 (r.federal.finding.qualifiedHome,r.federal.homeReduction,r.federal.finding.insolvent,
   r.federal.finding.taxable,r.state.finding.taxable,r.owner.federal.line.netTax,r.owner.california.netTax,r.owner.netTax)
end TaxLaw.ExclusionLaw
