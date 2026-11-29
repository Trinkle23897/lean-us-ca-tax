import TaxLaw.CombinedTwoKOnes
namespace TaxLaw.MembersLaw
open Lean
open PteLedger
def Posted (x : TwoMembers) (v : EntityBook) :=
   v.operating.annual = 800 ∧
   2*v.federalOrdinaryEach + v.operating.feeDue + v.operating.annual + thisCashYear x.payments.deposits
      = x.netAfterGuaranteesBeforeAnnualTaxFeeOrPte ∧
   v.stateOrdinaryEach=v.federalOrdinaryEach+v.deductibleStateTaxesEach ∧
   2*v.deductibleStateTaxesEach = v.operating.annual + thisCashYear x.payments.deposits ∧
   v.election.procedure.amountWithOtherTaxOrFee=v.operating.annual+v.operating.feeDue+v.election.result.additionalTax

theorem cash_and_tax (x : TwoMembers) (v : EntityBook) (ok : books x=.ok v) : Posted x v := by
  obtain ⟨_,levy,pay,tax,s,book⟩ := entity_entries _ _ ok
  obtain ⟨_,_,la,ext,_,_,dates⟩ := payment_evidence _ _ _ _ pay
  have c: v.datedPayments.paidDuring2025 = thisCashYear x.payments.deposits := by rw [←dates];rfl
  have l := ((entity_duties ..).mp levy).2.1
  have t := ((by_period ..).mp tax).2.2.2.2.1
  have a : v.election.procedure.amountWithOtherTaxOrFee =
      v.operating.annual+v.operating.feeDue+v.election.result.additionalTax := by rw [l,t];rfl
  simp only [supportBook,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at s
  have f := congrArg EntityBook.federalOrdinaryEach book
  have d := congrArg EntityBook.deductibleStateTaxesEach book
  have u := congrArg EntityBook.stateOrdinaryEach book
  simp only [makeBook] at f d u
  unfold Posted
  omega

def Balanced (b : EntityBook) (p : Person) (award : Nat) (r : SeparateReturn) :=
   let j := r.filed
   j.income.california.worldAGI-j.income.federal.line.agi = b.deductibleStateTaxesEach ∧
   j.income.california.worldAGI-j.income.california.source.agi =
      (if p.resident then 0 else (p.earnedWages:Int)-p.californiaWages) ∧
   j.income.netTax=j.income.federal.line.netTax+j.income.california.netTax ∧
   j.income.california.creditsUsed.pte = j.account.applied ∧
   j.account.applied+j.account.lapsed+total Lot.available j.account.carry =
     total Lot.available p.previousCredits+award

theorem traced_person (x : TwoMembers) (b : EntityBook) (p : Person) (n : Nat) (v : SeparateReturn)
    (posted : Posted x b) (h : FiledPerson x b p n v) : Balanced b p n v := by
  obtain ⟨g,_,_,f,_,j⟩ := h
  obtain ⟨adj,a,u,_,_⟩ := applied_once _ _ _ _ j
  have m := posted.2.2.1
  simp only [linesMatch,Bool.and_eq_true,beq_iff_eq,stateTrade] at g
  refine ⟨by omega,?_,by rw [adj];rfl,u,?_⟩
  · cases w : p.resident <;> simp [w] at g ⊢ <;> omega
  · rw [a]; simp [allCredits,total]

theorem claim_in_order (x : TwoMembers) (b : EntityBook) (p : Person) (n : Nat) (v : SeparateReturn)
    (h : FiledPerson x b p n v) (o : Reciprocal.Overlap) (twice : p.taxedTwice = some o) :
    ∃ c, v.sharedCredits=some c ∧ crossing p.resident (scheduleInput o v.filed)=some c ∧
      c.otherStateUsed = v.filed.income.california.creditsUsed.otherState ∧
      c.pteUsed = v.filed.income.california.creditsUsed.pte := by
  obtain ⟨_,g,r,_⟩ := h
  have j := congrArg SeparateReturn.sharedCredits r
  simp only [creditAgrees,completePerson,postOther,twice,Option.bind_some] at j g
  cases t : crossing p.resident (scheduleInput o v.filed) <;> simp [t] at j g
  exact ⟨_,j,rfl,g.1⟩
end TaxLaw.MembersLaw
