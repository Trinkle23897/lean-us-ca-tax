import TaxLaw.FireRegister
namespace TaxLaw.ExclusionLaw
open Lean
set_option maxHeartbeats 1600000
open Cancellation
def DebtLines (x : Cancellation.Cancellation) (ca : Bool) (y : Impact) : Prop :=
 let p:=balanceAfter x ca y
 Gives (if ca then .adjustment else .grossDebt) (.discharge x.debt) (.discharge y.finding) ∧
 Gives (if ca then .adjustment else .grossDebt) (.credits p) (.credits (y.ledger,y.creditReductions?)) ∧
 Ranked ca x.debt y.finding ∧
 UsedFirst ca (y.finding.reducing*unit ca) (priority ca p.after) y.ledger ∧
 y.ledger.unusedExclusionUnits+consumed y.ledger=y.finding.reducing*unit ca ∧
 ∃ n, retainedBasis x.debt=.ok n ∧ y.homeReduction=min n y.finding.qualifiedHome
theorem each_loan (x : Cancellation.Cancellation) (ca : Bool) (y : Impact)
    (ind : x.debt.cCorporation=false) (t : impact x ca=.ok y) : DebtLines x ca y := by
 obtain ⟨a,b,n⟩:=discharge_account x ca y t
 rw [ind] at a
 have z:=((ordered_accounts _ _ _).mp b).2.2.2.1
 change UsedFirst ca (y.finding.reducing*unit ca) (priority ca (balanceAfter x ca y).after) y.ledger at z
 have k := (spends_in_order _ _ _ _).mpr z
 refine ⟨?_,?_,((prepared_exclusion _ _ _ _).mp a).2,z,?_,n⟩
 · rw [entered];cases ca <;> exact liftRule Reply.discharge a
 · rw [entered];cases ca <;> exact liftRule Reply.credits b
 · rw [← k];exact balanced _ _ _

def DischargeReturn (x : Request) (v : Total) : Prop :=
 DebtLines x.ledger false v.federal ∧ DebtLines x.ledger true v.state ∧
 Gives .debt2025 (.discharge x.ledger.debt) (.discharge v.federal.finding) ∧
 Personal.calculate (updatedDebt x v.federal v.state)=.ok v.owner ∧
 v.owner.netTax=v.owner.federal.line.netTax+v.owner.california.netTax
theorem both_ledgers (x : Request) (v : Total) (h : complete x=.ok v) :
 DischargeReturn x v := by
 obtain ⟨ind,a,b,t⟩:=debt_pair x v h
 have neg : x.ledger.debt.cCorporation=false := by grind
 have first:=each_loan _ _ _ neg a
 obtain ⟨q,_,g⟩:=Personal.selected_return _ _ t
 refine ⟨first,each_loan _ _ _ neg b,?_,t,g ▸ Personal.net_balance _ q⟩
 rw [entered]
 exact (entered _ _ _).mp first.1
def debtCodes : List Code :=
 [.grossDebt,.adjustment,.residenceDebt,.incomePlan,.reliefClass,.university,.debtorCompany,.afterDischarge,.groupStock]
end TaxLaw.ExclusionLaw
