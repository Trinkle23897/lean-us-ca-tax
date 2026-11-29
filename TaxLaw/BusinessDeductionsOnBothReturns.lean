import TaxLaw.BusinessPhaseBoundaries
import TaxLaw.FarmVerification
namespace TaxLaw.ExpenseLaw
open Lean
open TaxCode.Individual (Filing)
open QBI (ReturnFacts Account worksheet)
deriving instance Repr, ToJson, FromJson for ReturnFacts

/-- Section 199A(a) plus a verified pass-through to an eligible
    patron under (g)(2). Corporation here means an ordinary C
    corporation outside the agricultural cooperative rules. -/
def electedBook (q : ReturnFacts) := worksheet q.filing q.taxableBefore q.netCapitalDividends q.data

def qbiBoth (ca : Bool) (x : ReturnFacts) : Option (Nat × Nat) :=
   if ca || x.corporation then some (0,0)
   else if !QBI.valid x.data then none
   else some (QBI.underA x,(electedBook x).cooperativeG)

def Section199A (ca : Bool) (x : ReturnFacts) (d : Nat × Nat) :=
  ((ca ∨ x.corporation) ∧ d=(0,0)) ∨
  (¬ca ∧ ¬x.corporation ∧ QBI.valid x.data ∧
    d.1 = min ((electedBook x).business+(electedBook x).reitAndPTP.component)
            (QBI.fifth (x.taxableBefore-x.netCapitalDividends)) ∧
    d.2 = min x.data.cooperativeDPADNotified (x.taxableBefore-d.1) ∧ d.1+d.2≤x.taxableBefore)

theorem combined_cap_first (ca : Bool) (x : ReturnFacts) (d : Nat × Nat) :
   qbiBoth ca x = some d ↔ Section199A ca x d := by
  let q := electedBook x
  have a : min (q.business+q.reitAndPTP.component)
          (QBI.fifth (x.taxableBefore-x.netCapitalDividends))=q.underA := rfl
  have g : min x.data.cooperativeDPADNotified (x.taxableBefore-q.underA)=q.cooperativeG := rfl
  have bound : q.underA+q.cooperativeG≤x.taxableBefore := (QBI.cap_before_cooperative ..).2.1
  have same : QBI.underSectionA x=q.underA := rfl
  cases d
  simp [qbiBoth,Section199A,QBI.underA,same,show electedBook x=q from rfl,a];grind

def formedBook (f : Filing) (v : Personal.Output) (g : Nat) (q : Account) : ReturnFacts :=
  let y := v.federal.line
  ⟨f,(max 0 (y.agi-y.deduction-y.belowTheLine)).toNat,g,q,false⟩

def BookOnForms (x : ReturnFacts) (v : Personal.Output) :=
  let d := electedBook x
  v.federal.audit.qualifiedBusinesses?=some d ∧ v.federal.line.qbiDeduction=d.underA+d.cooperativeG ∧
  qbiBoth false x=some (d.underA,d.cooperativeG) ∧ qbiBoth true x=some (0,0) ∧
  v.netTax=v.federal.line.netTax+v.california.netTax

theorem used_on_the_filed_form (x : Personal.Input) (q : Account) (v : Personal.Output)
    (ready : QBI.valid q) (ok : Personal.calculate (QBI.withBook x (some q)) = .ok v) :
    ∃ f g, BookOnForms (formedBook f v g q) v := by
  obtain ⟨f,g,detail,tax,together⟩ := Growers.chosen_deduction _ _ _ ok
  refine ⟨f,g,detail,?_,?_,rfl,together⟩
  · rw [tax];exact Int.natCast_add _ _
  · simp [qbiBoth,QBI.underA,QBI.underSectionA,electedBook,formedBook,ready]

def qbiGrouped (joinBusinesses : Bool) : ReturnFacts :=
   ⟨.single,284250,0,QBI.items joinBusinesses,false⟩

theorem state_does_not_absorb_losses :
  qbiBoth false (qbiGrouped true)=some (10000,0) ∧
  qbiBoth false (qbiGrouped false)=some (5000,0) ∧
  qbiBoth true (qbiGrouped true)=some (0,0) := by decide +kernel
end TaxLaw.ExpenseLaw
