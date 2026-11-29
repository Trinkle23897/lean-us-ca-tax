import TaxLaw.LedgerOfThreeReturns
namespace TaxLaw.MembersLaw
open Lean
open StateOwner PassThrough
def ownerNet (x : TwoMembers) (p : Person) :=
  if p.consents then stateGrossShare x+p.guaranteedServices else 0

theorem consented_amount (x : TwoMembers) (p : Person) :
    consentingAmount (namedShare p x) = ownerNet x p := by
  cases a : p.consents <;> simp [consentingAmount,eligibleShare,namedShare,ownerNet,a]
  omega

def Elected (x : TwoMembers) (b : EntityBook) :=
   b.election.result.bindingElection=b.datedPayments.prepaymentAndFilingPass ∧
   (b.election.result.bindingElection → b.election.result.qualifiedNet=ownerNet x x.first+ownerNet x x.second ∧
    b.firstCredit=amount (ownerNet x x.first) ∧ b.secondCredit=amount (ownerNet x x.second)) ∧
   (¬b.election.result.bindingElection → b.firstCredit=0 ∧ b.secondCredit=0 ∧ b.election.result.additionalTax=0)

theorem paid_for_each (x : TwoMembers) (b : EntityBook) (ok : books x=.ok b) : Elected x b := by
  obtain ⟨_,_,pay,tax,_,book⟩ := entity_entries _ _ ok
  obtain ⟨_,_,la,ext,_,_,a⟩ := PteLedger.payment_evidence _ _ _ _ pay
  have t := ((by_period ..).mp tax).2.2.2.2.1
  let e := requested x b.datedPayments.firstByDeadline b.datedPayments.originalElectionFiled
  have ready : entityEligible e := by simp [e,requested,entityEligible,namedShare]
  have first : PteLedger.firstDue (paidPeriod x b.datedPayments).period = true := by
    change PteLedger.firstDue ⟨⟨2025,1,1⟩,⟨2025,12,31⟩⟩ = true
    decide +kernel
  have post : b.election.result = outcome false true e := by
    rw [t];simp only [PteLedger.annually,first]; rfl
  have accept : b.election.result.bindingElection = allowed false true e := by rw [post];rfl
  have one := congrArg EntityBook.firstCredit book
  have two := congrArg EntityBook.secondCredit book
  simp only [makeBook,memberAward,consented_amount] at one two
  refine ⟨?_,?_,?_⟩
  · rw [accept]
    simp only [allowed,ready,Bool.true_and,Bool.false_or]
    simp only [e,requested,shortCents,requiredCents,↓reduceIte,←a]
    rfl
  · intro h
    refine ⟨?_,by simp [h] at one;exact one,by simp [h] at two;exact two⟩
    rw [accept] at h
    simp only [post,outcome,h,↓reduceIte]
    simp [netAmount,e,requested,consented_amount]
  · intro h
    refine ⟨by simp [h] at one;exact one,by simp [h] at two;exact two,?_⟩
    rw [accept] at h
    simp [post,outcome,h,amount]

def Independent (x : TwoMembers) (r : FamilyOfReturns) :=
    Three x r ∧ Posted x r.company ∧ Elected x r.company ∧
    Balanced r.company x.first r.company.firstCredit r.first ∧
    Balanced r.company x.second r.company.secondCredit r.second ∧
    r.twoIndividualsAndLLCIncludingFee = r.company.operating.annual + (r.company.operating.feeDue:Int) +
      r.company.election.result.additionalTax +
      (r.first.filed.income.federal.line.netTax+r.first.filed.income.california.netTax) +
      (r.second.filed.income.federal.line.netTax+r.second.filed.income.california.netTax)
theorem actual_three (x : TwoMembers) (v : FamilyOfReturns) (success : together x = .ok v) :
    Independent x v := by
  have c:=(three_filings ..).mp success
  have e:=cash_and_tax _ _ c.1
  have f:=traced_person _ _ _ _ _ e c.2.1
  have q:=traced_person _ _ _ _ _ e c.2.2.1
  refine ⟨c,e,paid_for_each _ _ c.1,f,q,?_⟩
  rw [c.2.2.2,f.2.2.1,q.2.2.1,e.2.2.2.2]
  omega
end TaxLaw.MembersLaw
