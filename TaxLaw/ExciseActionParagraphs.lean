import TaxLaw.LiteralDispatch
import TaxLaw.MonthlyExciseBalances
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean

-- Keep the existing, separately specified determination. Even malformed
-- facts have a row (request review). No paragraph disappears on failure.
inductive RefundActionResult where
  | determination (answer : LiteralLaw.Reply)
  | verifyChronologyAndFacts
  | waived
  | simpleInterestCents (cents : Nat)
  | verifyRatesAndCycle
  deriving Repr, DecidableEq, ToJson
def refundActionConclusion (w : LiteralLaw.Code) (x : LiteralLaw.Question) : RefundActionResult :=
  match (LiteralLaw.findRule w x).result with
  | none => .verifyChronologyAndFacts
  | some v => .determination v
def refundActionNorm (w : LiteralLaw.Code) (x : LiteralLaw.Question) :=
  clause True False (refundActionConclusion w x)
theorem refund_paragraph_reuses_specification (w : LiteralLaw.Code) (x : LiteralLaw.Question)
    (v : LiteralLaw.Reply) :
    judge (refundActionNorm w x) = .enacted (.determination v) ↔ (LiteralLaw.findRule w x).permits v := by
  rw [←(LiteralLaw.findRule w x).correct v]
  cases h : (LiteralLaw.findRule w x).result <;>
    simp [judge,refundActionNorm,clause,refundActionConclusion,h]
def refundActionRows {α} (src : String) (w : LiteralLaw.Code)
    (ask : α → LiteralLaw.Question) (x : α) : Plan RefundActionResult :=
  sentence src (refundActionNorm w (ask x))
def privateCarAward (x : LiteralLaw.Judgment) : LiteralLaw.Question :=
  -- The words "this part" in §11575 mean Part 6.
  .award {x with part := 6}
def refundNoticeRows (src : String) (w : LiteralLaw.NoticeLaw)
    (x : LiteralLaw.CourtSteps) : Plan RefundActionResult :=
  let first := [refundActionNorm (.notice w) (.when x)]
  let waived := (LiteralLaw.afterMail w x).any (·.expressWaiver)
  ⟨src,if w.waives then [first,[clause waived False .waived]] else [first]⟩
theorem timely_timber_suit_avoids_waiver (x : LiteralLaw.CourtSteps) (v : LiteralLaw.NoticeResult)
    (h : LiteralLaw.afterMail (.waiver 38601) x = some v) (t : v.maySueOnTheseTerms) :
    claimAt (decidePlan (refundNoticeRows "38613" (.waiver 38601) x)) 1 0 = some .unmet := by
  have n := LiteralLaw.no_waiver_in_time _ _ _ h t
  simp [claimAt,decidePlan,refundNoticeRows,LiteralLaw.NoticeLaw.waives,judge,clause,h,n]

structure AwardWithRates where
  piece : LiteralLaw.InterestPiece
  rates : Observations
  deriving Repr, ToJson, FromJson
def amountOnAward (w : LiteralLaw.InterestLaw) (x : AwardWithRates) : Option Nat := do
  let result ← LiteralLaw.rateFor w x.piece
  match result with
  | .noJudgment => return 0
  | .simple65915d cents first last monthly =>
    if first == last || cents == 0 then return 0
    if monthly then
      chargeByCycle false true (first == ElectronicExcise.monthEnd first) cents x.rates none first last
    else
      chargeInterest cents false true x.rates (California.Statute.plusDays 1 first) last
def refundAwardInterestRows (src : String) (w : LiteralLaw.InterestLaw)
    (x : AwardWithRates) : Plan RefundActionResult :=
  let amount := amountOnAward w x
  ⟨src,[[refundActionNorm (.accrual w) (.interest x.piece),
    clause (x.piece.judgment && amount.isSome) False (.simpleInterestCents (amount.getD 0)),
    clause (amount.isNone && (LiteralLaw.rateFor w x.piece).isSome) False .verifyRatesAndCycle]]⟩
theorem timber_month_and_delegated_cutoff :
    let piece := LiteralLaw.InterestPiece.mk true 365000 ⟨2025,2,28⟩
       (.refund ⟨2025,3,31⟩ ⟨2025,3,1⟩ .department)
    let x := AwardWithRates.mk piece ordinaryObservations
    amountOnAward .timber x = some 1521 ∧
    amountOnAward (.general true false false) x = some 50 ∧
    amountOnAward (.general false false false) x = none := by decide +kernel
theorem state_office_and_type_of_collection :
    let p := LiteralLaw.Process.mk true .stateOffice .collect .fee true true false false
    (LiteralLaw.prevent .officeFee p).processForbidden ∧
    !(LiteralLaw.prevent .officeTax p).processForbidden ∧
    !(LiteralLaw.prevent .officeFee {p with against := .stateOfficer}).processForbidden := by decide +kernel
end TaxLaw.StateProcedureLaw
