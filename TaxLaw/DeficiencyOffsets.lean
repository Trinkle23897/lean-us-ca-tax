import TaxLaw.OverpaymentInterestPeriods
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean

structure CrossPeriodBalance where
  samePayerAndPart : Bool
  current : AssessedBalance
  other : InterestOnExcess
  assessedPenaltiesCents : Nat
  electedAmountCents : Option Nat
  deriving Repr, ToJson, FromJson
def debitInterestLaw (src : String) :=
  match src with
  | "38413" | "38422" => "38451" | "6483" | "6512" => "6591"
  | "60356" => "60314" | "7714" => "7674"
  | "40073" | "40082" => "40072" | "41072" | "41081" => "41071"
  | "30203" | "30222" => "30202" | "8778" | "8802" => "8777"
  | _ => src
def creditInterestLaw (src : String) : Option String :=
  match src with
  | "38413" | "38422" => some "38606" | "6483" | "6512" => some "6907"
  | "60356" => some "60524" | "7714" => some "8130"
  | "40073" | "40082" => some "40116" | "41081" => some "41105"
  | "46252" => some "46506" | _ => none
def permitsOffset (q : CrossPeriodBalance) :=
  q.samePayerAndPart && q.current.periodEnding.valid && q.other.periodEnding.valid &&
   q.current.periodEnding != q.other.periodEnding && q.other.overpaidOn.valid &&
   q.current.paid.valid && q.other.overpaidOn.stamp ≤ q.current.paid.stamp && q.other.overpaidCents > 0
structure OffsetResult where
  availableCents : Nat
  dueCents : Nat
  limitCents : Nat
  appliedCents : Nat
  deriving Repr, DecidableEq
def postedOffset (debt excess election : Nat) : OffsetResult :=
  let maximum := min debt excess
  ⟨excess,debt,maximum,min maximum election⟩
def crossPeriodOffset (src : String) (q : CrossPeriodBalance) : Option OffsetResult := do
  guard (permitsOffset q)
  let charge ← assessedInterest (debitInterestLaw src) q.current
  let interest ← match creditInterestLaw src with
    | none => some 0
    | some rule => excessivePaymentInterest rule {q.other with settlement := .credit q.current.paid}
  let debt := q.current.liabilityExcludingPenaltiesCents + q.assessedPenaltiesCents + charge
  return postedOffset debt (q.other.overpaidCents + interest) (q.electedAmountCents.getD 0)
def offsetClauses (src : String) (making : Bool) (q : CrossPeriodBalance) :=
  let consider := making && permitsOffset q
  let computed := crossPeriodOffset src q
  let ready := consider && computed.isSome
  let amounts := computed.getD ⟨0,0,0,0⟩
  let carry := (creditInterestLaw src).isSome
  [clause consider False (Effect.instruction (if carry then
       "May offset other periods' overpayments and their interest against underpayments, interest and penalties."
     else "May offset other periods' overpayments against underpayments, interest and penalties.")),
   clause ready False (.cents amounts.limitCents),
   clause (ready && q.electedAmountCents.isSome) False (.cents amounts.appliedCents),
   clause (ready && q.electedAmountCents.isSome) False (.cents (amounts.dueCents - amounts.appliedCents)),
   clause (consider && !ready) False (.review "Verify the rates and credit and debit periods through the offset date.")]
def deficiencyOffsetRows (src : String) (q : CrossPeriodBalance) : Plan Effect :=
  ⟨src,[offsetClauses src true q]⟩
def comparativeOffset : CrossPeriodBalance :=
  ⟨true,{exampleBalance with paid := ⟨2025,5,31⟩},creditExample,20000,some 180000⟩
theorem difference_with_credit_interest :
    (crossPeriodOffset "41072" comparativeOffset).map OffsetResult.limitCents = some 120000 ∧
    (crossPeriodOffset "41081" comparativeOffset).map OffsetResult.limitCents = some 122000 ∧
    (crossPeriodOffset "6483" comparativeOffset).map OffsetResult.dueCents = some 141100 :=
  by decide +kernel
theorem both_sides_limit_offset (debt credit election : Nat) :
    (postedOffset debt credit election).appliedCents ≤ debt ∧
    (postedOffset debt credit election).appliedCents ≤ credit ∧
    (postedOffset debt credit election).appliedCents ≤ election := by
  unfold postedOffset
  dsimp
  omega
end TaxLaw.StateProcedureLaw
