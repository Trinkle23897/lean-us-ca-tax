import TaxLaw.LoanDeductionsOnBothForms
namespace TaxLaw.AnnualTaxLaw
open Lean
def VerdictTable :=
  List.zipWith (fun letter id => "(" ++ letter ++ ") Criminal Complaint #" ++ id ++ ".")
       ["A","B","C","D","E","F","G","H","I","J"] Charity.complaints

theorem prescribed_complaints :
   (Code.schoolBar.words.drop 2).take 10=VerdictTable ∧ Charity.complaints.length=10 ∧
   Charity.complaints.Nodup := by decide +kernel

theorem separately_enacted :
  Code.farmPayment.words=Code.farmParallel.words ∧ Code.paidWhen.words≠Code.paidParallel.words ∧
  ∃ opening closing : String, Code.paidWhen.words.take 4=Code.paidParallel.words.take 4 ∧
     Code.paidWhen.words.drop 4=[opening ++ "three-taxable-year" ++ closing] ∧
     Code.paidParallel.words.drop 4=[opening ++ "three taxable year" ++ closing] := by
  refine ⟨rfl,by decide +kernel,?_,?_,rfl,?_,?_⟩
  · exact "(3) The net amount of the adjustments required to be taken into account by the taxpayer under Chapter 6 " ++
          "(commencing with Section 17551) shall be taken into account ratably over the "
  · exact " period beginning with that taxpayer’s first taxable year beginning on or after January 1, 2002."
  all_goals decide +kernel

theorem parallel_effects (p : Accounts.Flex) (q : PayYear) :
    consequence (ask .farmPayment (.options p))=consequence (ask .farmParallel (.options p)) ∧
    consequence (ask .paidWhen (.correction q))=consequence (ask .paidParallel (.correction q)) := ⟨rfl,rfl⟩

def PostedUtility (x : TwoLenders) (y : Personal.Output) :=
   let v := utilityAmount x.efficiency
   let n := v.amountOnScheduleCA27
   Gives .efficiency (.equipment x.efficiency) (.equipment v) ∧
   Personal.calculate (homeForm x n)=.ok y ∧
   (homeForm x n).base.household=(homeForm x 0).base.household ∧
   ∀ h fed, let line := fun k => California.itemized h (homeForm x k).base.california.items fed
     (line n).beforeLimit=(line 0).beforeLimit+n ∧ (line n).forAMT=(line 0).forAMT+n

theorem exact_utility_on_state_return (x : TwoLenders) (y : Personal.Output)
    (success : homeReturn x=.ok y) : PostedUtility x y := by
  unfold homeReturn at success
  split at success <;> try contradiction
  exact ⟨rfl,success,rfl,fun h f => interest_outside_floor x h f _⟩

def PostedRental (x : CitedProperties) (y : CitedYear) :=
  oneMatch x ∧
  Gives .reportOwner (.monthly x.notices) (.monthly y.adjustment) ∧
  Gives .substandard (.monthly x.notices) (.monthly y.adjustment) ∧
  y.adjustment.restrictedMonths.Nodup ∧
  (∀ n, n∈y.adjustment.restrictedMonths ↔ n∈y.adjustment.informationMonths ∨ n∈y.adjustment.citationMonths) ∧
  BarrierLaw.PostedLosses (afterNotice x y.adjustment.denied) y.schedules

theorem rental_overlap_on_state_books (x : CitedProperties) (y : CitedYear)
    (success : rentalsWithNotices x=.ok y) : PostedRental x y := by
  obtain ⟨one,e,rest⟩ := passed_through_passive_limits x y success
  refine ⟨one,?_,?_,rest⟩
  all_goals
    rw [entered]
    change (monthsResult false x.notices).map Reply.monthly=some (Reply.monthly y.adjustment)
    simp only [e,Option.map_some]

theorem paired_contract_readings (x : Alt.Contract) (n : Alt.Selected) :
    (Gives .longContract (.project x) (.project n) ↔ Gives .beforeAct (.project x) (.project n)) ∧
    (Gives .building (.project x) (.project n) ↔ Gives .beforeAct (.project x) (.project n)) := by
  simp only [entered];exact ⟨Iff.rfl,Iff.rfl⟩
end TaxLaw.AnnualTaxLaw
