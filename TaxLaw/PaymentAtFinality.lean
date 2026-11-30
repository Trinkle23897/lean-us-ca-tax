import TaxLaw.ReconsiderationOfExcise
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure CreditedPayment where
  day : Date
  principalCents : Nat
  chargesCents : Nat
  deriving Repr, ToJson, FromJson
structure BalanceAtFinality where
  proceeding : ReviewPetition
  principalCents : Nat
  interestInDeterminationCents : Nat
  penaltiesInDeterminationCents : Nat
  payments : List CreditedPayment
  asOf : Date
  remittancePayee : Agency
  filedWithBoard : Bool
  copyOfNoticeFiled : Bool
  deriving Repr, ToJson, FromJson
def unpaidAt (x : BalanceAtFinality) (date : Date) : Option (Nat × Nat) := do
  guard (date.valid && x.payments.all (fun p => p.day.valid))
  let paid := x.payments.filter (fun p => p.day.stamp ≤ date.stamp)
  let tax := x.principalCents - (paid.map CreditedPayment.principalCents).sum
  let charges := x.interestInDeterminationCents + x.penaltiesInDeterminationCents -
                 (paid.map CreditedPayment.chargesCents).sum
  return (tax,charges)
def excludesCharges (basis : String) :=
  !["32271","43201","45201","46201","50113","55061"].contains basis
-- Statutes naming the amount of the determination and CDTFA's Compliance
-- Policy and Procedures Manual ch. 7 (unpaid assessed tax) can diverge.
def finalityFigures (basis : String) (x : BalanceAtFinality) (unpaid : Nat × Nat) : Nat × Nat :=
  let base := if excludesCharges basis then x.principalCents
     else x.principalCents + x.interestInDeterminationCents + x.penaltiesInDeterminationCents
  if unpaid.1 + unpaid.2 == 0 then (0,0)
  else (Procedure.penaltyTen base,Procedure.penaltyTen unpaid.1)
def finalityPayee (basis : String) : Option Agency :=
  match basis with | "60310" => some .board | "7670" => some .controller | _ => none
def penaltyAtFinality (basis : String) (x : BalanceAtFinality) : Option (Nat × Nat) := do
  let last ← redeterminationFinal basis x.proceeding
  guard (x.asOf.valid && last.stamp < x.asOf.stamp)
  let unpaid ← unpaidAt x last
  return finalityFigures basis x unpaid
def payAtFinalityRows (src basis : String) (x : BalanceAtFinality) : Plan Effect :=
  let r := x.proceeding
  let fuel := basis == "7670" || basis == "60310"
  let covered := ordinaryAssessment basis r.originalSection || (fuel && shortenedReview basis r.originalSection)
  let due := redeterminationFinal basis r
  let figures := penaltyAtFinality basis x
  let amount := figures.getD (0,0)
  let charged := covered && figures.isSome &&
      due.any (fun day => (unpaidAt x day).any (fun left => left.1 + left.2 > 0))
  let payee := finalityPayee basis
  let form := x.filedWithBoard && x.copyOfNoticeFiled && payee == some x.remittancePayee
  let short := shortenedReview basis r.originalSection
  let missing := !x.asOf.valid || !x.payments.all (fun p => p.day.valid)
  ⟨src,[[clause (covered && !short) False (.instruction "Due and payable when the determination becomes final."),
    clause (covered && due.isSome) False (.deadline (due.getD x.asOf)),
    clause (covered && short) False (.instruction "Check immediate payment and 10-day contest rules for this determination."),
    clause charged False (.instruction (if excludesCharges basis then
        "10% of the determination excluding interest and penalties. Compare the manual's unpaid tax computation."
       else "The statute says 10% of the amount determined due. Compare the inclusive amount with the manual's unpaid tax computation.")),
    clause charged False (.cents amount.1),
    clause (charged && amount.1 != amount.2) False (.cents amount.2),
    clause (charged && amount.1 != amount.2) False
       (.review "Amounts differ. Verify partial payments, allocation, the penalty base and any relief."),
    clause (covered && fuel) False (.instruction ("Board must furnish a copy of the notice. File that copy with the board and remit to the " ++
       agencyName (payee.getD .board) ++ ".")),
    clause (covered && fuel && !x.payments.isEmpty && !form) False (.review "Check the payee, notice copy and filing with the board."),
    clause (covered && (due.isNone || missing)) False (.review "Verify all petitions, service, dates and credits.")]]⟩

structure MotorFuelNotice where
  fromSupplierUnderPart : Bool
  receivedByBoardCents : Nat
  boardDeterminationUnderChapter : Option Nat
  selfDeterminationUnderPart : Option Nat
  deriving Repr, ToJson, FromJson
def motorFuelLedgerRows (src : String) (q : MotorFuelNotice) : Plan Effect :=
  let deposit := q.fromSupplierUnderPart && q.receivedByBoardCents > 0
  let notify := q.boardDeterminationUnderChapter.isSome || q.selfDeterminationUnderPart.isSome
  ⟨src,if src == "7715" then [[
      clause deposit False (.instruction "Board deposits in the state treasury for the Controller and transmits payment advices to the Controller."),
      clause deposit False (.cents q.receivedByBoardCents)]]
    else [[clause notify False (.instruction "Board must notify the Controller of all determinations. Controller keeps records."),
      clause q.boardDeterminationUnderChapter.isSome False (.cents (q.boardDeterminationUnderChapter.getD 0)),
      clause q.selfDeterminationUnderPart.isSome False (.cents (q.selfDeterminationUnderPart.getD 0))]]⟩
def debtExample (basis : String) : BalanceAtFinality :=
  ⟨reviewExample basis,10000,170,30,[⟨⟨2025,7,16⟩,4000,0⟩,⟨⟨2025,7,17⟩,6000,200⟩],
    ⟨2025,7,17⟩,(finalityPayee basis).getD .board,true,true⟩
theorem deadline_credits_and_payee :
    let q := debtExample "6481"
    penaltyAtFinality "6481" q = some (1000,600) ∧
    penaltyAtFinality "6481" {q with payments := [⟨⟨2025,7,16⟩,10000,200⟩]} = some (0,0) ∧
    penaltyAtFinality "32271" (debtExample "32271") = some (1020,600) ∧
    finalityPayee "60310" = some .board ∧ finalityPayee "7670" = some .controller :=
  by decide +kernel
theorem motor_fuel_records_separate :
    let q : MotorFuelNotice := ⟨false,400,none,some 0⟩
    claimAt (decidePlan (motorFuelLedgerRows "7715" q)) 0 1 = some .unmet ∧
    claimAt (decidePlan (motorFuelLedgerRows "7716" q)) 0 2 = some (.enacted (.cents 0)) :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
