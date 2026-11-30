import TaxLaw.PropertyWithholdingOrders
import TaxLaw.Options

namespace TaxLaw.HouseholdCreditsLaw
open Lean
open California (Date)
open TaxLaw.CodeConstructionLaw (clause Plan)

inductive PaymentKind where
  | earnings706011 | deposit9102
  | contractor | dividend | rent | royalty | residual | patentRight | resourceRight
  | serviceOrSalesContract | periodicEnforceable | otherCoveredPayment
  deriving Repr, DecidableEq, ToJson, FromJson

def includedPayment (p : PaymentKind) :=
  p != .earnings706011 && p != .deposit9102

structure LevyPayment where
  kind : PaymentKind
  -- For a balance already due and still payable at receipt, use the receipt date.
  payable : Date
  cents : Nat
  deriving Repr, ToJson, FromJson

structure ContinuingLevy where
  form : ServiceMethod
  electronicConsent : Bool
  coveredRecipientAndDebt : Bool
  naturalPerson : Bool
  statedCents : Nat
  served : Date
  received : Date
  withdrawn : Option Date
  payments : List LevyPayment
  deriving Repr, ToJson, FromJson

def levyDates (l : ContinuingLevy) :=
  l.served.valid && l.received.valid && l.served.stamp ≤ l.received.stamp &&
  (ISO.afterMonths l.received 12).valid && l.withdrawn.all (·.valid) &&
  l.payments.all (fun p => p.payable.valid)

def levyAuthority (l : ContinuingLevy) :=
  levyDates l && l.served.stamp ≥ 20210101 && l.coveredRecipientAndDebt &&
  (l.form != .electronic || l.electronicConsent)

def endingOn (l : ContinuingLevy) :=
  let anniversary := ISO.afterMonths l.received 12
  match l.withdrawn with
  | some d => if d.stamp < anniversary.stamp then d else anniversary
  | none => anniversary

def rate18671 (l : ContinuingLevy) := if l.naturalPerson then 2500 else 10000
def eventShare (l : ContinuingLevy) (p : LevyPayment) :=
  if levyAuthority l && includedPayment p.kind && l.received.stamp ≤ p.payable.stamp &&
      p.payable.stamp < (endingOn l).stamp
  then rate18671 l * p.cents else 0

-- Exact units of 1/10,000 cent. Draw against ONE outstanding balance.
def collectUpTo : Nat → List Nat → List Nat
  | _, [] => []
  | cap, v::rest => min cap v :: collectUpTo (cap-v) rest

theorem capped_stream (shares : List Nat) (due : Nat) :
    (collectUpTo due shares).sum = min due shares.sum := by
  induction shares generalizing due with
  | nil => simp [collectUpTo]
  | cons p ps ih =>
    simp only [collectUpTo,List.sum_cons,ih]
    omega

-- Supply events in order of payment for the allocation. Only the total
-- is returned by the section query, and that total is order-independent.
def remittances (l : ContinuingLevy) :=
  collectUpTo (10000*l.statedCents) (l.payments.map (eventShare l))

theorem order_independent_total (due : Nat) (xs ys : List Nat) (same : xs.Perm ys) :
    (collectUpTo due xs).sum = (collectUpTo due ys).sum := by
  rw [capped_stream, capped_stream]
  apply congrArg (min due)
  induction same with
  | nil => rfl
  | cons a p ih => simp only [List.sum_cons, ih]
  | swap a b l => simp only [List.sum_cons, Nat.add_left_comm]
  | trans p q ih₁ ih₂ => exact ih₁.trans ih₂

theorem one_levy_one_limit (l : ContinuingLevy) :
    (remittances l).sum ≤ 10000*l.statedCents := by
  unfold remittances
  rw [capped_stream]
  exact Nat.min_le_left _ _

theorem no_employee_or_deposit_levy (l : ContinuingLevy) (p : LevyPayment)
    (x : p.kind = .earnings706011 ∨ p.kind = .deposit9102) : eventShare l p = 0 := by
  rcases x with h | h <;> simp [eventShare,includedPayment,h]

def continuingRows (l : ContinuingLevy) : Plan AuditOutcome :=
  let valid := levyAuthority l
  let dated := levyDates l && l.served.stamp ≥ 20210101
  ⟨"18671",[
    [clause (¬levyDates l) False .dateOrTimeFactsNeeded,
     clause valid False (.instruct "Withhold from payments due and becoming due. Transmit on the FTB schedule.")],
    [clause valid False (.deadline (some (endingOn l))),
     clause valid False (.instruct "Stop earlier if the notice amount is fully withheld.")],
    [clause valid False (.scaledCents (remittances l).sum)],
    [clause valid l.naturalPerson (.rateBps 10000)],
    [clause (valid ∧ l.naturalPerson) False (.rateBps 2500)],
    [clause dated False (.instruct "Personal or first-class service may also be used for connected documents.")],
    [clause (dated ∧ l.form = .electronic) (¬l.electronicConsent) (.instruct "Electronic service authorized.")],
    [clause dated False (.instruct "Exclude statutory earnings and deposit account funds.")],
    [clause dated False (.instruct "Include contractor, dividend, rent, royalty, residual, patent and resource payments.")],
    [clause dated False (.instruct "Include service and sales contract payments, subject to the statutory exclusions.")],
    [clause dated False (.instruct "Include periodic payments under enforceable obligations.")],
    [clause (levyDates l) False (.check dated)]]⟩

def successiveRents (individual : Bool) : ContinuingLevy :=
  ⟨.electronic,true,true,individual,81001,⟨2025,4,1⟩,⟨2025,4,2⟩,none,
    [⟨.rent,⟨2025,4,2⟩,200001⟩,⟨.deposit9102,⟨2025,4,15⟩,500000⟩,
     ⟨.rent,⟨2025,5,2⟩,200001⟩,⟨.rent,⟨2026,4,2⟩,200001⟩]⟩

theorem fractional_first_rent :
    remittances (successiveRents true) = [500002500,0,310007500,0] ∧
    remittances (successiveRents false) = [810010000,0,0,0] ∧
    (remittances {(successiveRents true) with withdrawn := some ⟨2025,5,2⟩}).sum =
      500002500 := by decide +kernel

end TaxLaw.HouseholdCreditsLaw
