import TaxLaw.IndividualClaimClocks
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive DeductionProvision where
  | rtc24347 | rtc24348 | irc166 | irc165g | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive LossItem where
  | debt | security | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive RecoveryItem where
  | badDebt | priorTax | delinquency | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive LossEvent where
  | worthlessDeduction
  | erroneousIrc111InclusionOnAdjustment (recovery : RecoveryItem)
  deriving Repr, DecidableEq, ToJson, FromJson
structure WorthlessnessClaim where
  clock : IncomeClaimClock
  item : LossItem
  provision : DeductionProvision
  event : LossEvent
  attributedCents : Nat
  prescribedFilingDay : Date
  boardFoundWithoutClaimOnAppeal : Option Date
  deriving Repr, ToJson, FromJson
def qualifiesForSevenYears (q : WorthlessnessClaim) : Bool :=
  q.attributedCents > 0 && q.event != .erroneousIrc111InclusionOnAdjustment .other &&
  match q.item with
  | .debt => q.provision == .rtc24348 || q.provision == .irc166
  | .security => q.provision == .rtc24347 || q.provision == .irc165g ||
      (q.event == .worthlessDeduction && (q.provision == .rtc24348 || q.provision == .irc166))
  | .other => false
def worthlessClaimEnd (q : WorthlessnessClaim) : Option Date := do
  guard (qualifiesForSevenYears q && q.prescribedFilingDay.valid && validIncomeDates q.clock)
  withClosures (claimAnniversary q.clock q.prescribedFilingDay 84) q.clock.qualifyingClosures
def extendedLossGap (q : WorthlessnessClaim) : Option (Date × Date) := do
  let seven ← worthlessClaimEnd q
  let ordinary ← incomeOrdinaryEnd q.clock
  if taxpayerClaimEvent q.clock then
    guard (ordinary.stamp < q.clock.eventDate.stamp && q.clock.eventDate.stamp ≤ seven.stamp)
    return ReleaseRefund.interestGap ordinary (.inl q.clock.eventDate)
  else
    let filed ← q.boardFoundWithoutClaimOnAppeal
    guard (filed.valid && ordinary.stamp < filed.stamp && filed.stamp ≤ seven.stamp &&
      filed.stamp ≤ q.clock.eventDate.stamp && !ordinaryPreserved true q.clock)
    return ReleaseRefund.interestGap ordinary (.inr filed)
def lossClaimRows (src : String) (q : WorthlessnessClaim) : Plan Effect :=
  let day := worthlessClaimEnd q
  let amount := min (preservedPortion q.clock) q.attributedCents
  let gap := extendedLossGap q
  let filing := taxpayerClaimEvent q.clock && withinIncomeTerm q.clock day
  let row := if src == "19312" then
     [clause day.isSome False (Effect.instruction "Replace §19306 with seven years from the prescribed filing day for the portion attributable to qualifying worthlessness or erroneous IRC §111 recovery."),
      clause day.isSome False (.deadline (day.getD q.prescribedFilingDay)),
      clause filing False (.cents amount)]
    else
     [clause gap.isSome False (.instruction "No interest on the otherwise barred portion from the day after ordinary expiration through six months from claim or, without a claim, through filing of the appeal where the board found an overpayment."),
      clause gap.isSome False (.cents amount),
      clause gap.isSome False (.deadline ((gap.map Prod.fst).getD q.prescribedFilingDay)),
      clause gap.isSome False (.deadline ((gap.map Prod.snd).getD q.prescribedFilingDay))]
  ⟨src,[row]⟩
def worthlessExample : WorthlessnessClaim :=
   ⟨{extendedClaimClock with eventDate := ⟨2033,4,15⟩,disability := ReturnsAndCollectionLaw.activeHistory},
     .security,.irc166,.worthlessDeduction,500,⟨2026,4,15⟩,none⟩
theorem debt_recovery_and_interest_gap :
    let w := worthlessExample
    let recovered := {w with event := .erroneousIrc111InclusionOnAdjustment .badDebt}
    qualifiesForSevenYears w ∧ !qualifiesForSevenYears recovered ∧
    qualifiesForSevenYears {recovered with item := .debt} ∧
    extendedLossGap w = some (⟨2030,10,16⟩,⟨2033,10,15⟩) ∧
    extendedLossGap {w with clock := {w.clock with eventDate := ⟨2033,4,16⟩}} = none :=
    by decide +kernel

structure InterstatePayment where
  clock : IncomeClaimClock
  otherStatePaidOn : Date
  allowedUnder : Nat
  attributedCents : Nat
  deriving Repr, ToJson, FromJson
def stateTaxCreditEnd (q : InterstatePayment) : Option Date := do
  let d := q.otherStatePaidOn
  guard (d.valid && d.year ≥ 2009 && d.stamp ≤ q.clock.eventDate.stamp &&
    q.attributedCents > 0 && 18001 ≤ q.allowedUnder && q.allowedUnder ≤ 18006)
  let ordinary ← incomeOrdinaryEnd q.clock
  withClosures (Remedy.laterDate ordinary (Procedure.months d 12)) q.clock.qualifyingClosures
def otherStateClockRows (src : String) (q : InterstatePayment) : Plan Effect :=
  let day := stateTaxCreditEnd q
  let timely := taxpayerClaimEvent q.clock && withinIncomeTerm q.clock day
  ⟨src,[
    [clause day.isSome False (.instruction "For the attributable income tax overpayment use the later of §19306 or one year from other-state payment."),
     clause day.isSome False (.deadline (day.getD q.otherStatePaidOn)),
     clause timely False (.cents (min q.attributedCents (preservedPortion q.clock)))],
    directRow (q.otherStatePaidOn.valid && q.otherStatePaidOn.year ≥ 2009)
     "Provision applies to tax paid to another state on or after January 1, 2009."]⟩
def interstateExample : InterstatePayment :=
  ⟨extendedClaimClock,⟨2030,4,12⟩,18001,1200⟩
theorem other_state_clock_limits :
    stateTaxCreditEnd interstateExample = some ⟨2031,4,12⟩ ∧
    stateTaxCreditEnd {interstateExample with allowedUnder := 18007} = none ∧
    stateTaxCreditEnd {interstateExample with otherStatePaidOn := ⟨2008,12,31⟩} = none := by decide +kernel
end TaxLaw.StateProcedureLaw
