import TaxLaw.MovablesDue
import TaxLaw.TendersForCountyBills

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open Secured (Moment)

structure UnsecuredBillClock where
  fiscal : Nat
  enrolled : Date
  holidaysIncludingShortenedNextDays : List Date
  firstCloseMinute : Nat
  nextCloseMinute : Nat
  evaluated : Moment
  fullyPaid : Option Moment
  judgment : Option Moment
  principal : Nat
  unpaidAtInitialPenalty : Nat
  transferredWithPenalty : Option Nat
  actualCollectionCosts : Nat
  tooSmallToBill : Bool
  convincedBillToProperAddressNotReceived : Bool
  shownDelinquentBecauseCollectorFailedToSend : Bool
  reducedOn1607Application : Bool
  assessedUnder : String
  assesseeCausedEscape : Bool
  corrected : Option Date
  monthlyUnpaidToCorrection : List Nat
  deriving Repr, ToJson, FromJson
def unsecuredOrdinary (p : UnsecuredBillClock) : Date :=
  if p.enrolled.stamp≤p.fiscal*10000+731 then ⟨p.fiscal,8,31⟩ else UnsecuredBooks.lastFollowing p.enrolled
def unsecuredReduced (p : UnsecuredBillClock) :=
  p.reducedOn1607Application && UnsecuredBooks.reductionAllowed p.assessedUnder p.assesseeCausedEscape
def unsecuredInitialDay (p : UnsecuredBillClock) :=
  if unsecuredReduced p then (p.corrected.map (California.Statute.plusDays 30)).getD (unsecuredOrdinary p)
  else unsecuredOrdinary p
def monthEndExtension (p : UnsecuredBillClock) (d : Date) :=
  if (California.Statute.plusDays 1 d).month==d.month then some d
  else Returns.following d p.holidaysIncludingShortenedNextDays
def unsecuredStop (p : UnsecuredBillClock) :=
  (p.fullyPaid.toList ++ p.judgment.toList).foldl (fun earliest d => if d.value<earliest.value then d else earliest) p.evaluated
def unsecuredExtraMonths (p : UnsecuredBillClock) : Option Nat := do
  let transfer := p.transferredWithPenalty.isSome
  let gate := Procedure.monthEndAfter (unsecuredInitialDay p) 2
  let last ← monthEndExtension p gate
  let stop := unsecuredStop p
  if !transfer && stop.value≤(Moment.mk last (Secured.closing p.nextCloseMinute)).value then return 0
  let first := if transfer then Date.mk p.fiscal 7 1 else California.Statute.plusDays 1 gate
  if stop.day.stamp<first.stamp then return 0
  return OwnerRedemption.monthIndex stop.day-OwnerRedemption.monthIndex first+1
def unsecuredBillRows (src : String) (p : UnsecuredBillClock) : Plan RegionalEffect :=
  let original := unsecuredOrdinary p
  let normal := (monthEndExtension p original).getD original
  let reduced := unsecuredReduced p
  let correction := p.corrected.getD original
  let nominal := unsecuredInitialDay p
  let actual := monthEndExtension p nominal
  let last := actual.getD nominal
  let months := unsecuredExtraMonths p
  let dates := actual.isSome && months.isSome && p.holidaysIncludingShortenedNextDays.all Date.valid && (monthEndExtension p original).isSome &&
    momentOk p.evaluated && p.fullyPaid.all momentOk && p.judgment.all momentOk && p.enrolled.valid &&
    p.firstCloseMinute<1440 && p.nextCloseMinute<1440 && paidByDate p.evaluated.day (some p.enrolled)
  let deadline := fun d => Moment.mk d (Secured.closing p.firstCloseMinute)
  let lateAt := fun d => p.evaluated.value>(deadline d).value && !p.fullyPaid.any (fun t => t.value≤(deadline d).value)
  let waive := p.convincedBillToProperAddressNotReceived || p.shownDelinquentBecauseCollectorFailedToSend
  let transfer := p.transferredWithPenalty.isSome
  let ok := dates && p.unpaidAtInitialPenalty≤p.principal && (!reduced || paidByDate p.evaluated.day p.corrected)
  let late := ok && (transfer || lateAt last)
  let ten := if late && !waive && !transfer then (p.unpaidAtInitialPenalty : Rat)/10 else 0
  let extra := if late && !waive then (p.principal : Rat)*3*(months.getD 0)/200 else 0
  let first := p.enrolled.stamp≤p.fiscal*10000+731
  let payment := fun bool => dueOn (ok && bool) last ++ measured (ok && bool) ten
  let regular := !transfer && !reduced
  let interest := ok && reduced && lateAt normal && correction.stamp≥original.stamp
  if src=="2910.1" then ⟨src,[regionalRow (!p.tooSmallToBill && p.principal>0)
      "May mail or electronically send promptly on receiving roll, at least 30 days before delinquency.",
    regionalRow true "Nonreceipt alone preserves lien and penalties." ++ regionalRow waive "Cancel delinquent penalties.",
    parcelTest p.convincedBillToProperAddressNotReceived,parcelTest p.shownDelinquentBecauseCollectorFailedToSend]⟩
  else if src=="2922.5" then ⟨src,[regionalRow reduced "Apply §4985." ++ seek (reduced && !ok) "Review correction date, delinquency, penalty base and calendar.",
    measured interest ((p.monthlyUnpaidToCorrection.sum : Rat)/100) ++ payment reduced,measured (ok && reduced) extra,
    regionalRow (!UnsecuredBooks.reductionAllowed p.assessedUnder p.assesseeCausedEscape) "Assessment excluded."]⟩
  else ⟨src,[payment (regular && first) ++ seek (!ok) "Verify roll, holidays, payment and local cutoff." ++
    regionalRow reduced "Use reduced-assessment rules of §2922.5.",
    payment (regular && !first),regionalRow (ok && transfer) "Keep transferred penalty. Only additional charges from July 1." ++
      regionalAmount (ok && transfer) (p.transferredWithPenalty.getD 0),
    measured (ok && !reduced) extra ++ regionalRow late "Stop additional penalties at payment or judgment.",
    regionalRow late "May collect actual costs through payment." ++ regionalAmount late p.actualCollectionCosts,
    regionalRow (ok && last != nominal) "Month-end holiday. Pay in full by later of 5 p.m. and close on next open day." ++
      dueOn (ok && !transfer && last != nominal) last]⟩
def unsecuredDispute (cut : Bool) : UnsecuredBillClock :=
  ⟨2025,⟨2025,7,31⟩,[⟨2025,9,1⟩],1020,1020,⟨⟨2026,5,1⟩,900⟩,none,some ⟨⟨2026,1,3⟩,660⟩,
    700000,700000,none,3000,false,false,false,cut,"531.2",false,some ⟨2025,9,24⟩,[700000]⟩
theorem judgment_stops_monthly_penalty :
    unsecuredExtraMonths (unsecuredDispute false) = some 3 ∧
    unsecuredExtraMonths (unsecuredDispute true) = some 1 ∧
    unsecuredReduced {(unsecuredDispute true) with assesseeCausedEscape := true} = false := by decide +kernel
end TaxLaw.StateProcedureLaw
