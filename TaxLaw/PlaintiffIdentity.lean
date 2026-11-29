import TaxLaw.RefundPrerequisites
namespace TaxLaw.LiteralLaw
open Lean
inductive PaidBy where
  | amount | payment | tax | supplier | taxpayer | assigneeAlone | assigneeOfUser
  deriving DecidableEq,ToJson,FromJson,Repr
def PaidBy.terms : PaidBy → String
  | .amount => "the person paying the amount or by any person other than the person who paid the amount"
  | .payment => "the person making the payment or by any person other than the person making the payment"
  | .tax => "the person paying the tax or by any person other than the person who paid the tax"
  | .supplier => "the supplier paying the tax or by any person other than the person who paid the tax"
  | .taxpayer => "the taxpayer paying the tax or by any person other than the person who has paid the tax"
  | .assigneeAlone => "the person who paid the amount"
  | .assigneeOfUser => "the user"
def PaidBy.needsPayer (k : PaidBy) := k != .assigneeAlone && k != .assigneeOfUser
structure Litigant where
  against : Agency
  tax : Bool
  payer : PaidBy
  deriving DecidableEq,Repr,ToJson,FromJson
def Litigant.text (l : Litigant) := [
  "A judgment shall not be rendered in favor of the plaintiff in any action brought against the " ++
  l.against.text ++ " to recover any " ++ (if l.tax then "tax" else "amount") ++
  " paid when the action is brought by or in the name of an assignee of " ++ l.payer.terms ++ "."]
structure Plaintiff where
  amountPaidSought : Bool
  taxPayment : Bool
  defendantOrStatutorySuccessor : Agency
  byOrInNameOfAssigneeOfPayer : Bool
  byOrInNameOfAssigneeOfUser : Bool
  payerIsSupplier : Bool
  payerIsTaxpayer : Bool
  byNonpayer : Bool
  deriving Repr,ToJson,FromJson
def assignee (r : PaidBy) (x : Plaintiff) :=
  if r == .assigneeOfUser then x.byOrInNameOfAssigneeOfUser else
  x.byOrInNameOfAssigneeOfPayer && (r != .supplier || x.payerIsSupplier) &&
     (r != .taxpayer || x.payerIsTaxpayer)
def judgmentBar (l : Litigant) (x : Plaintiff) :=
  testBar (x.amountPaidSought && (!l.tax || x.taxPayment) && x.defendantOrStatutorySuccessor == l.against)
     (assignee l.payer x || (l.payer.needsPayer && x.byNonpayer))
def JudgmentBasis (l : Litigant) (x : Plaintiff) := BarRule
  (x.amountPaidSought ∧ (l.tax → x.taxPayment) ∧ x.defendantOrStatutorySuccessor = l.against)
  (assignee l.payer x ∨ (l.payer ≠ .assigneeAlone ∧ l.payer ≠ .assigneeOfUser ∧ x.byNonpayer))
theorem judgment_parties (l : Litigant) (x : Plaintiff) (z : Restriction) :
    judgmentBar l x = z ↔ JudgmentBasis l x z := by
  rw [judgmentBar,restriction]
  cases z <;> simp [BarRule,JudgmentBasis,PaidBy.needsPayer] <;> grind
theorem sale_party (x : Plaintiff) (yes : x.amountPaidSought)
    (board : x.defendantOrStatutorySuccessor = .board) :
    judgmentBar ⟨.board,false,.amount⟩ x = .barred ↔
     x.byOrInNameOfAssigneeOfPayer ∨ x.byNonpayer := by
  simp [judgment_parties,JudgmentBasis,BarRule,yes,board,assignee]
def litigantReading (l : Litigant) : Reading Plaintiff Restriction :=
  ⟨l.text,fun x => some (judgmentBar l x),JudgmentBasis l,by simp [judgment_parties]⟩
end TaxLaw.LiteralLaw
