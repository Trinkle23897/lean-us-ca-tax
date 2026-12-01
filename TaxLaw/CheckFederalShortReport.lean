import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalShortArbitrage
import TaxLaw.CheckFederalShortClosing
import TaxLaw.CheckFederalShortWorthlessness

namespace TaxLaw.CheckFederalShortReport
open Lean StatutoryCheck

open California (Date)
open CheckFederalShortPositions
open CheckFederalShortPeriods
open CheckFederalShortClosing
open CheckFederalShortCharacter
open CheckFederalShortWorthlessness (Limitation)
open CheckFederalShortArbitrage (Change Additional)
open CheckFederalEnergyCosts (Period)

structure Trade where
  year : Period
  seller : Scope
  contract : Contract
  actual : Option Settlement
  worthlessnessWhileOpen : Option CheckFederalShortWorthlessness.Event
  deriving Repr, ToJson, FromJson

structure Report where
  closed : Date
  classifiedThisYear : Option Characters
  pairedCommodityUnits : Nat
  periodStartsThisYear : List Reset
  worthlessnessAssessment : Option Limitation
  deriving Repr, DecidableEq, ToJson

inductive Result where
  | report (amount : Report)
  | addPutPremium (lot cents : Nat)
  | deemedShort (change : Additional)
  -- An open short has no current close. These resets apply to
  -- intervening dispositions if ultimately covered as stated.
  | pending (ifCapital ifDealerOrdinary : List Reset)
  | recognizedWhileOpen (gain : Report) (ifCapital ifDealerOrdinary : List Reset)
  | recognizedBeforeCover (gain delivery : Report)
  deriving Repr, DecidableEq, ToJson

structure Realization where
  day : Date
  economics : Closing
  exceptedPut : Bool
  timeLimit : Option Limitation

def price (t : Trade) (z : Realization) :=
  if z.exceptedPut then some ({} : Inventory)
  else inventory t.seller z.day z.economics.capital (put t.contract)

noncomputable def lotsDue (t : Trade) (z : Realization) :=
  if !z.exceptedPut then periodsDue t.seller z.day z.economics.capital (put t.contract)
  else some ({} : Inventory)

def report (t : Trade) (z : Realization) (i : Inventory) (c : Option Characters) :=
  Result.report ⟨z.day,c,i.pairedCommodityUnits,
    CheckFederalShortArbitrage.during t.seller t.year false i.resets,z.timeLimit⟩

def assignment := "Trace which delivered units are subject to both holding-period and character rules"
def identity := "Determine substantial identity of the relevant securities or commodity contracts"

def settle (t : Trade) (z : Realization) : Outcome Result :=
  match price t z with
  | none => .needs identity
  | some i =>
    if !t.year.includes z.day then .special (report t z i none)
    else match classify t.seller.units z.economics i with
    | none => .needs assignment
    | some q => .ordinary (report t z i (some q))

def settlementDue (t : Trade) (z : Realization) (y : Outcome Result) : Prop :=
  (lotsDue t z = none ∧ y = .needs identity) ∨
  ∃ i, lotsDue t z = some i ∧
    (if t.year.first.stamp ≤ z.day.stamp ∧ z.day.stamp ≤ t.year.last.stamp then
      let c := classification t.seller.units z.economics i
      (c = none ∧ y = .needs assignment) ∨ ∃ q, c = some q ∧ y = .ordinary (report t z i (some q))
    else y = .special (report t z i none))

theorem year_of_cover (t : Trade) (z : Realization) (y : Outcome Result) :
    settle t z = y ↔ settlementDue t z y := by
  have h : price t z = lotsDue t z := by simp [price,lotsDue,period_rules]; grind
  simp only [settle,settlementDue,h,sale_character]
  cases lotsDue t z with
  | none => simp; exact eq_comm
  | some i =>
    simp [Period.includes]
    cases classification t.seller.units z.economics i <;> simp <;> grind

def check := "Supply the dated trade and full covering lot, including identification and discharge to the broker"
def extension := "Identify any Treasury rule extending section 1233(h)(1) to this derivative"

def recorded (t : Trade) :=
  t.year.valid && t.seller.valid && designationValid t.seller t.contract &&
    t.actual.all (validClose t.seller t.contract) &&
    t.worthlessnessWhileOpen.all (fun w => w.valid t.seller.opened)

def execute (t : Trade) (z : Settlement) : Outcome Result :=
  let sameDay := identifiedLot t.seller t.contract z.event
  if z.day.stamp < t.year.first.stamp then .outside
  else if (disposed z.event).isNone && sameDay.isSome then
    if t.year.includes z.day then .special (.addPutPremium (sameDay.getD 0) (premium t.contract)) else .outside
  else match closing t.seller t.contract z with
    | none => .needs check
    | some c => settle t ⟨z.day,c,sameDay.isSome,none⟩

def deliveryDue (t : Trade) (z : Settlement) (y : Outcome Result) : Prop :=
  let k := identifiedLot t.seller t.contract z.event
  if t.year.first.stamp > z.day.stamp then y = .outside
  else if k.isSome ∧ (disposed z.event).isNone then
    if t.year.includes z.day then
      ∃ id, exception t.seller t.contract z.event id ∧ y = .special (.addPutPremium id (premium t.contract))
    else y = .outside
  else (closing t.seller t.contract z = none ∧ y = .needs check) ∨
    ∃ c, closing t.seller t.contract z = some c ∧ settlementDue t ⟨z.day,c,k.isSome,none⟩ y

theorem cover_or_premium (t : Trade) (z : Settlement) (y : Outcome Result) :
    execute t z = y ↔ deliveryDue t z y := by
  simp only [execute,deliveryDue,← same_day_identified,← year_of_cover]
  cases identifiedLot t.seller t.contract z.event <;>
    cases closing t.seller t.contract z <;> simp <;> grind

end TaxLaw.CheckFederalShortReport
