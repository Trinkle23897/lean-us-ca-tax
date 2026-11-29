import TaxLaw.TransactionsWithInsiders
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (Conflict Breach)
open California (Date)

theorem earliest_in_list (ds : List (Option Date)) (limit : Date) :
    let earliest := ds.foldr EmployeePlan.earliest limit
    earliest.stamp ≤ limit.stamp ∧
      (earliest=limit ∨ some earliest ∈ ds) ∧
      (∀ d, some d ∈ ds → earliest.stamp ≤ d.stamp) := by
  induction ds with
  | nil => simp
  | cons h t ih =>
    simp only [List.foldr_cons,List.mem_cons]
    cases h <;> simp [EmployeePlan.earliest] <;> grind

theorem no_later_than_event (q : Conflict) (d : Date) (inYear : d.stamp ≤ (Date.mk 2025 12 31).stamp)
    (event : some d ∈ [q.deficiencyMailed,q.taxAssessed,q.reversedAndMadeWhole]) :
    ∃ e ∈ EmployeePlan.periodEnd q, e.stamp ≤ d.stamp := by
  let ds := [q.deficiencyMailed,q.taxAssessed,q.reversedAndMadeWhole]
  let close := Date.mk 2025 12 31
  have any : ds.any (fun tx => tx.any (fun n => n.stamp ≤ close.stamp)) := by
    rw [List.any_eq_true]
    exact ⟨some d,event,by simpa [close] using inYear⟩
  exact ⟨ds.foldr EmployeePlan.earliest close,by
    simp only [EmployeePlan.periodEnd,show [q.deficiencyMailed,q.taxAssessed,q.reversedAndMadeWhole]=ds from rfl,
               show Date.mk 2025 12 31=close from rfl,any,ite_true];simp,
    (earliest_in_list ds close).2.2 d event⟩

structure PledgedOrLost where
  kind : Breach
  marketJanuary1 : Nat
  accountValueOnDay : Nat
  day : Date
  deriving Repr, ToJson, FromJson

def amountDeemed (x : PledgedOrLost) : Option (Nat × Date) :=
  if !x.day.valid2025 then none else
  match x.kind with
  | .pledge v => if v>x.accountValueOnDay then none
                 else some (EmployeePlan.deemed x.kind x.marketJanuary1 x.day)
  | _ => some (EmployeePlan.deemed x.kind x.marketJanuary1 x.day)

theorem ira_collateral_or_status (x : PledgedOrLost) (v : Nat × Date) :
    amountDeemed x = some v ↔ x.day.valid2025 ∧
      ((x.kind=.disqualifyingTransaction ∧ v=(x.marketJanuary1,Date.mk 2025 1 1)) ∨
       (x.kind=.pledge v.1 ∧ v.1≤x.accountValueOnDay ∧ v.2=x.day) ∨
       (x.kind=.neither ∧ v=(0,x.day))) := by
  cases v; cases h:x.kind <;> simp [amountDeemed,EmployeePlan.deemed,h,Date.valid2025] <;> grind
end TaxLaw.RetirementLaw
