import TaxLaw.Assessment
import TaxLaw.Home

namespace TaxLaw.Secured
open California Lean

/-! One ordinary, nonsupplemental real-property valuation on the secured
    roll, FY 2025-26. Instants are local minutes. This models the two
    delinquency points and their ensuing charges, not redemption. -/
def dueDate (second : Bool) : Date :=
  if second then ⟨2026,2,1⟩ else ⟨2025,11,1⟩

def dateOfDelinquency (second : Bool) : Date :=
  if second then ⟨2026,4,10⟩ else ⟨2025,12,10⟩

structure Moment where
  day : Date
  minute : Nat
  deriving DecidableEq, ToJson, FromJson, Repr

def Moment.value (m : Moment) := m.day.stamp * 1440 + m.minute

inductive Received
  | notByDeadline
  | acceptedAt (whenPaid : Moment)
  | deemedDate2512 (qualifyingDate : Date)
  deriving ToJson, FromJson, Repr

structure Term where
  /-- All legal holidays in the relevant period. Include a §2619
      ordinance closing the next business day or shortening that day. -/
  nonBusinessDates : List Date
  effectiveClosingMinute : Nat
  received : Received
  /-- Only cancellations actually approved, e.g. under §4985.2. -/
  canceledCents : Nat
  deriving ToJson, FromJson, Repr

def candidates (second : Bool) : List Date :=
  let d := dateOfDelinquency second
  (List.range (32-d.day)).map fun i => {d with day := d.day+i}

/-- Reject situations requiring a search beyond the month. -/
def adjusted (second : Bool) (closed : List Date) : Option Date :=
  (candidates second).find? (openDay closed)

theorem earliest (second : Bool) (closed : List Date) (d : Date) :
    adjusted second closed = some d ↔ openDay closed d ∧
      ∃ before after, candidates second = before ++ d :: after ∧
        ∀ x ∈ before, !(openDay closed x) :=
  List.find?_eq_some_iff_append

theorem open_original (second : Bool) (days : List Date)
    (h : openDay days (dateOfDelinquency second)) :
    adjusted second days = some (dateOfDelinquency second) := by
  have head : (candidates second).head? = some (dateOfDelinquency second) := by
    cases second <;> decide +kernel
  unfold adjusted
  cases e : candidates second with
  | nil => simp [e] at head
  | cons d _ =>
    have k : d = dateOfDelinquency second := by simpa [e] using head
    simp [k,h]

theorem selected_business_day (second : Bool) (days : List Date) (d : Date)
    (h : adjusted second days = some d) :
    d.valid ∧ Home.ordinal d % 7 < 5 ∧ d ∉ days := by
  have h' := List.find?_some h
  simpa [openDay, and_assoc] using h'

def closing (minute : Nat) := max (17*60) minute

def timely (m : Moment) : Received → Bool
  | .notByDeadline => false
  | .acceptedAt t => t.value < m.value
  | .deemedDate2512 d => d.stamp ≤ m.day.stamp

theorem date_relief (d : Date) (n : Nat) : timely ⟨d,n⟩ (.deemedDate2512 d) := by
  simp [timely]

structure Detail where
  due : Date
  deadline : Moment
  installmentCents : Nat
  timely : Bool
  penaltyCents : Nat
  recordCostCents : Nat
  canceledCents : Nat
  extraCents : Nat
  deriving Repr, ToJson, DecidableEq

def gross (amount cost : Nat) (late second : Bool) :=
  if amount > 0 && late then Property.delinquencyCents amount cost second else 0

def extras (amount cost : Nat) (late second : Bool) (canceled : Nat) :=
  gross amount cost late second - canceled

theorem cancellation_cap (a c : Nat) (late second : Bool) (waive : Nat)
    (h : waive ≤ gross a c late second) :
    extras a c late second waive + waive = gross a c late second := by
  unfold extras; omega

def item (p : Term) (second : Bool) (amount cost : Nat) : Except String Detail := do
  if p.effectiveClosingMinute ≥ 1440 || !p.nonBusinessDates.all Date.valid then
    throw "Check county calendar and local closing time"
  let some day := adjusted second p.nonBusinessDates | throw "No business day within month"
  let endTime : Moment := ⟨day, closing p.effectiveClosingMinute⟩
  match p.received with
  | .notByDeadline => pure ()
  | .acceptedAt t =>
    if !t.day.valid || t.minute ≥ 1440 || t.value = endTime.value then
      throw "Resolve exact receipt time near deadline"
  | .deemedDate2512 d =>
    if !d.valid then throw "Invalid deemed receipt date"
  let paid := timely endTime p.received
  let sum := gross amount cost (!paid) second
  let penalty := gross amount cost (!paid) false
  if p.canceledCents > sum then throw "Cancellation exceeds applicable charges"
  return ⟨dueDate second,endTime,amount,paid,penalty,sum-penalty,p.canceledCents,
           extras amount cost (!paid) second p.canceledCents⟩

structure Terms where
  lien : Realty.Lien
  oddCentOnSecond : Bool
  first : Term
  second : Term
  /-- Actual cost and the adopted fee, separately and per assessed entry. -/
  noticeCostCents : Nat
  authorizedNoticeCents : Nat
  /-- Includes: complete or no payment, valid legal receipt/deemed date,
      first paid before second, ordinary calendar and authorized cost or
      waiver only. No §2700 election, redemption, disaster or postponement. -/
  verifiedCalendarReceiptsAndNoSpecialRegime : Bool
  deriving Repr, FromJson, ToJson

structure Summary where
  tax : Property.Bill
  first : Detail
  second : Detail
  billedIncludingChargesCents : Nat
  deriving Repr, ToJson

def payDay : Received → Option Date
  | .notByDeadline => none
  | .acceptedAt m => some m.day
  | .deemedDate2512 d => some d

def ordered (first second : Received) : Bool :=
  match first, second with
  | _, .notByDeadline => true
  | .notByDeadline, _ => false
  | .acceptedAt u, .acceptedAt v => u.value ≤ v.value
  | a,b => (payDay a).any (fun u => (payDay b).any (fun v => u.stamp ≤ v.stamp))

theorem second_alone (s : Received) (h : (payDay s).isSome) :
    ordered .notByDeadline s = false := by cases s <;> simp_all [ordered,payDay]

def calculate (x : Terms) : Except String Summary := do
  if !x.verifiedCalendarReceiptsAndNoSpecialRegime || x.lien.directChargesCents != 0 then
    throw "Verify secured-real-only roll, dates, charge, approved reductions and receipt facts"
  if !ordered x.first.received x.second.received ||
      [x.first,x.second].any (fun p => (payDay p.received).any (fun d =>
        d.stamp < 20251101 || d.stamp > 20260630)) then
    throw "Verify receipts between due date and default. A second payment requires the first."
  let bill ← Realty.annual x.lien
  let (a,b) := Property.installments bill.totalCents 0 x.oddCentOnSecond false
  let first ← item x.first false a 0
  let second ← item x.second true b (min x.noticeCostCents x.authorizedNoticeCents)
  return ⟨bill,first,second,bill.totalCents+first.extraCents+second.extraCents⟩

end TaxLaw.Secured
