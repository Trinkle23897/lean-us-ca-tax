import TaxLaw.EarlyIncomeDates
import TaxLaw.AdministrativeRefundAppeals
import TaxLaw.RefundClockCalendar
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open California.Statute (plusDays)
open ReturnsAndCollectionLaw (History Incapacity Days TollTest qualifying validProvision paused withinClaim overlapHistory)

-- Extend only across the sorted, unique stopped days occurring before
-- expiration of this particular clock. Later disability cannot revive it.
def countBeforeExpiry (finish : Nat) : List Nat → Nat
  | [] => 0
  | day :: rest => if day ≤ finish then 1 + countBeforeExpiry (finish+1) rest else 0
theorem never_extend_beyond_stopped_days (days : List Nat) (limit : Nat) :
    countBeforeExpiry limit days ≤ days.length := by
  induction days generalizing limit with
  | nil => simp [countBeforeExpiry]
  | cons d rest ih =>
    have bound := ih (limit+1)
    simp only [countBeforeExpiry, List.length_cons]
    split <;> omega
def pausedEnd (first nominal : Date) (history : History) :=
  let last := (ReturnsAndCollectionLaw.span history.unable).map (·.afterLast)
  let days := paused .californiaIncome history (withinClaim history (civilDay first) (last.getD 0))
  plusDays (countBeforeExpiry (civilDay nominal) days) nominal
def ftbTollRows (src : String) (q : TollTest) : Plan Effect :=
  let h := q.history
  let w := q.elapsed
  let relevant := validProvision .californiaIncome q.provision && h.coveredIndividual
  let valid := h.usable && w.first ≤ w.afterLast
  let total := (paused .californiaIncome h w).length
  let matchesDays (v : Days) := max v.first w.first < min v.afterLast w.afterLast
  let qualifies := h.unable.any (fun x => qualifying .californiaIncome x && matchesDays x.days)
  ⟨src,[
    [clause (relevant && valid) h.alreadyBarredWhenActTookEffect (.instruction "Suspend this Part 10 individual's covered claim period on qualifying days under FTB proof requirements."),
     clause (relevant && valid) h.alreadyBarredWhenActTookEffect (.days total),
     clause (relevant && !valid) False (.review "Check disability and authorized-agent date intervals.")],
    directRow (relevant && valid && qualifies) "Unable to manage financial affairs because of a medically determinable impairment deemed terminal or expected to last continuously at least 12 months.",
    directRow (relevant && valid && h.spouseOrOtherAuthority.any matchesDays) "Exclude days when the spouse or anyone else had legal authority over financial matters.",
    [clause relevant h.alreadyBarredWhenActTookEffect (.instruction "Include qualifying disability beginning before, on or after September 23, 2002."),
     clause (relevant && h.alreadyBarredWhenActTookEffect) False (.instruction "A claim or refund already barred by law, including res judicata, on September 23, 2002 receives no suspension.")]]⟩
theorem suspension_at_expiry :
    let start : Date := ⟨2025,4,1⟩
    let stop : Date := ⟨2025,4,15⟩
    pausedEnd start stop (overlapHistory (civilDay stop-3) 12) = ⟨2025,4,20⟩ ∧
    pausedEnd start stop (overlapHistory (civilDay stop) 12) = ⟨2025,4,18⟩ ∧
    pausedEnd start stop (overlapHistory (civilDay stop+1) 12) = stop ∧
    pausedEnd start stop (overlapHistory (civilDay stop-3) 11) = stop := by decide +kernel

inductive ReliefEvent where
  | signedClaim (form : RefundForm) | deemedByReturn | ftbAllowsCredit | ftbMakesRefund
  | proposedOverpaymentMailed (ftbPrescribedPreprintedForm : Bool) | none
  deriving Repr, ToJson, FromJson
-- Compute separately for each overpaid portion. One late payment does
-- not extend the one-year clock for an earlier portion.
structure IncomeClaimClock where
  returnAccount : IncomeAdvances
  extension18567Or18604End : Option Date
  paymentKind : AdvanceKind
  actualPayment : Date
  prescribedPayment : Date
  availablePortionCents : Nat
  event : ReliefEvent
  eventDate : Date
  expiredAt2000Change : Bool
  disability : History
  qualifyingClosures : Option (List Date)
  deriving Repr, ToJson, FromJson
def taxpayerClaimEvent (q : IncomeClaimClock) : Bool :=
  match q.event with
  | .signedClaim form => refundFormValid "19322" form
  | .deemedByReturn => implicitIncomeRefund q.returnAccount && q.returnAccount.filedOn == some q.eventDate
  | _ => false
def preservingEvent (allowProposal : Bool) (q : IncomeClaimClock) :=
  match q.event with
  | .ftbAllowsCredit | .ftbMakesRefund => true
  | .proposedOverpaymentMailed printed => allowProposal && printed
  | _ => taxpayerClaimEvent q
def paymentForClaim (q : IncomeClaimClock) : Option Date :=
  if !q.actualPayment.valid then none
  else if incomeWithheld q.paymentKind || advanceEstimated q.paymentKind then
    some q.returnAccount.unextendedDue
  else deemedEarlyPayment q.actualPayment q.prescribedPayment
def validIncomeDates (q : IncomeClaimClock) :=
  let r := q.returnAccount
  r.unextendedDue.valid && q.eventDate.valid && q.disability.usable && r.filedOn.all Date.valid &&
    q.actualPayment.valid && q.actualPayment.stamp ≤ q.eventDate.stamp &&
    q.extension18567Or18604End.all (fun d => d.valid && r.unextendedDue.stamp ≤ d.stamp)
def extendClaim (q : IncomeClaimClock) (first finish : Date) :=
  if q.returnAccount.part == 10 && q.disability.coveredIndividual && !q.disability.alreadyBarredWhenActTookEffect
  then pausedEnd first finish q.disability else finish
def claimAnniversary (q : IncomeClaimClock) (first : Date) (months : Nat) :=
  extendClaim q first (Procedure.months first months)
def fourIncomeYears (q : IncomeClaimClock) : Option Date := do
  guard (validIncomeDates q && !q.expiredAt2000Change)
  let r := q.returnAccount
  let due := r.unextendedDue
  let latest ← withClosures (q.extension18567Or18604End.getD due) q.qualifyingClosures
  let timely := r.filedOn.filter (fun f => f.stamp ≤ latest.stamp && f.stamp ≤ q.eventDate.stamp)
  let start := Remedy.laterDate due (timely.getD due)
  return Remedy.laterDate (claimAnniversary q due 48) (claimAnniversary q start 48)
def incomeOrdinaryEnd (q : IncomeClaimClock) : Option Date := do
  let four ← fourIncomeYears q
  let paid ← paymentForClaim q
  let one := claimAnniversary q paid 12
  withClosures (Remedy.laterDate one four) q.qualifyingClosures
def withinIncomeTerm (q : IncomeClaimClock) (last : Option Date) :=
   q.eventDate.valid && last.any (fun d => q.eventDate.stamp ≤ d.stamp)
def ordinaryPreserved (allowProposal : Bool) (q : IncomeClaimClock) :=
  preservingEvent allowProposal q && withinIncomeTerm q (incomeOrdinaryEnd q)
def preservedPortion (q : IncomeClaimClock) : Nat :=
  match q.event with
  | .deemedByReturn => min q.availablePortionCents (min (deemedReturnExcess q.returnAccount)
         (originalOverpayment q.returnAccount-carriedIncomeAdvance q.returnAccount))
  | _ => q.availablePortionCents
def ordinaryIncomeRows (src : String) (q : IncomeClaimClock) : Plan Effect :=
  let day := incomeOrdinaryEnd q
  let preserved := ordinaryPreserved true q
  let r := q.returnAccount
  let unfiled := (incomeWithheld q.paymentKind || advanceEstimated q.paymentKind) &&
     !r.filedOn.any (fun d => d.valid && d.stamp ≤ q.eventDate.stamp)
  ⟨src,[
   [clause day.isSome False (.instruction "Use the latest of four years from timely filing, four from the unextended return date and one from this overpayment."),
    clause day.isSome False (.deadline (day.getD q.eventDate)),
    clause preserved False (.instruction "Timely claim, credit, refund or mailed proposal on the prescribed preprinted form preserves this portion."),
    clause preserved unfiled (.cents (preservedPortion q)),
    clause (day.isSome && !withinIncomeTerm q day) False (.instruction "Absent an earlier preserving event or special rule, later credit or refund is barred."),
    clause unfiled False (.instruction "For withholding and estimates, a return is required by §19307."),
    clause (day.isNone && !q.expiredAt2000Change) False (.review "Check payment, filing extension, disability intervals and holiday dates.")],
   [clause True q.expiredAt2000Change (.instruction "The 1999 amendment applies to open claims and refunds on January 1, 2000, regardless of the taxable year."),
    clause q.expiredAt2000Change False (.instruction "Do not reopen an expired claim under the amendment.")]]⟩
def extendedClaimClock : IncomeClaimClock :=
  let r := {incomeAdvanceExample with filedOn := some ⟨2026,10,15⟩}
  ⟨r,some ⟨2026,10,15⟩,.rtc18662,⟨2025,4,4⟩,r.unextendedDue,1000,.signedClaim completeForm,
    ⟨2030,10,17⟩,false,overlapHistory (civilDay ⟨2030,10,12⟩) 12,none⟩
theorem three_clocks_per_payment :
    let q := extendedClaimClock
    let delayed := {q with returnAccount := {q.returnAccount with filedOn := some ⟨2026,10,16⟩}}
    incomeOrdinaryEnd q = some ⟨2030,10,20⟩ ∧ ordinaryPreserved true q ∧
    incomeOrdinaryEnd delayed = some ⟨2030,4,15⟩ ∧
    incomeOrdinaryEnd {delayed with paymentKind := .other,actualPayment := ⟨2030,5,8⟩} = some ⟨2031,5,13⟩ ∧
    !ordinaryPreserved true {q with event := .proposedOverpaymentMailed false} :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
