import TaxLaw.CheckCaliforniaPropertyRoll

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

/-- Signed day numbers start at 1 on 2025-01-01 (Wednesday).
    Day 100 is April 10 and day 344 is December 10. -/
def nominalDay (f : SecuredYear) (second : Bool) : Int :=
  match f, second with
  | .ending2025, false => -21
  | .ending2025, true => 100
  | .starting2025, false => 344
  | .starting2025, true => 465

structure CountyDay where
  legalHoliday : Bool
  ordinaryClosingSecond : Nat
  /-- A closure ordered by the supervisors by ordinance or resolution.
      Zero means closed all day. -/
  closureBySupervisorsAtSecond : Option Nat
  deriving Repr, ToJson, FromJson

structure Cutoff where
  day : Int
  secondOfDay : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

def Cutoff.time (c : Cutoff) : Int := c.day*86400 + c.secondOfDay

def actualClose (d : CountyDay) : Nat :=
  min d.ordinaryClosingSecond (d.closureBySupervisorsAtSecond.getD d.ordinaryClosingSecond)

def closesAt (d : CountyDay) := max 61200 (actualClose d)

def isClosed (afterHoliday : Bool) (n : Int) (d : CountyDay) : Bool :=
  (n+1)%7 ≥ 5 || d.legalHoliday || (afterHoliday && d.closureBySupervisorsAtSecond.any (· < closesAt d))

def businessDay (next : Bool) (n : Int) (d : CountyDay) : Prop :=
  (n+1)%7 < 5 ∧ ¬d.legalHoliday ∧
    (∀ t, next → d.closureBySupervisorsAtSecond = some t → t ≥ 61200 ∧ t ≥ actualClose d)

theorem open_day_agrees (next : Bool) (n : Int) (d : CountyDay) :
    isClosed next n d = false ↔ businessDay next n d := by
  cases h : d.closureBySupervisorsAtSecond <;> simp [isClosed,businessDay,closesAt,h] <;> grind

def nextCutoff (next : Bool) (n : Int) : List CountyDay → Option Cutoff
  | [] => none
  | d :: more =>
    if d.ordinaryClosingSecond > 86400 then none
    else if isClosed next n d then nextCutoff true (n+1) more
    else some ⟨n,closesAt d⟩

def allowedCutoff (next : Bool) (n : Int) (calendar : List CountyDay) (t : Cutoff) : Prop :=
  match calendar with
  | [] => False
  | d :: more => d.ordinaryClosingSecond ≤ 86400 ∧
    ((businessDay next n d ∧ t.day = n ∧ t.secondOfDay ≥ 61200 ∧ t.secondOfDay ≥ actualClose d ∧
       (t.secondOfDay = 61200 ∨ t.secondOfDay = actualClose d)) ∨
      (¬businessDay next n d ∧ allowedCutoff true (n+1) more t))

theorem cutoff_agrees (days : List CountyDay) (n : Int) (next : Bool) (t : Cutoff) :
    nextCutoff next n days = some t ↔ allowedCutoff next n days t := by
  induction days generalizing n next with
  | nil => simp [nextCutoff,allowedCutoff]
  | cons d tail ih =>
    cases t
    cases h : isClosed next n d <;>
      simp [nextCutoff,allowedCutoff,closesAt,← open_day_agrees,← ih,h] <;> grind

structure SecuredCalendar where
  roll : Roll
  secondInstallment : Bool
  consecutiveDaysStartingAtNominalDeadline : List CountyDay
  deriving Repr, ToJson, FromJson

def holidayRun (alt : Bool) (x : SecuredCalendar) : Outcome Cutoff :=
  let n := nominalDay x.roll.fiscalYear x.secondInstallment
  if alternative x.roll != alt then .outside
  else match nextCutoff false n x.consecutiveDaysStartingAtNominalDeadline with
  | none => .needs "County calendar through the first eligible business day"
  | some t => if t.day == n then .ordinary t else .special t

def holidayLaw (alt : Bool) (x : SecuredCalendar) (y : Outcome Cutoff) : Prop :=
  let active := alt ↔ supervisorsOrdered x.roll
  let day := nominalDay x.roll.fiscalYear x.secondInstallment
  let permitted := allowedCutoff false day x.consecutiveDaysStartingAtNominalDeadline
  match y with
  | .outside => ¬active
  | .needs q => active ∧ (∀ t, ¬permitted t) ∧ q = "County calendar through the first eligible business day"
  | .ordinary t => active ∧ permitted t ∧ t.day = day
  | .special t => active ∧ permitted t ∧ t.day ≠ day

theorem holiday_agrees (alt : Bool) (x : SecuredCalendar) (y : Outcome Cutoff) :
    holidayRun alt x = y ↔ holidayLaw alt x y := by
  cases h : nextCutoff false (nominalDay x.roll.fiscalYear x.secondInstallment)
      x.consecutiveDaysStartingAtNominalDeadline <;>
    cases y <;> simp [holidayRun,holidayLaw,← alternative_agrees,← cutoff_agrees,h] <;> grind

def openCounty : CountyDay := ⟨false,61200,none⟩

def holiday (alt : Bool) : Rule :=
  rule (holidayLaw alt) (holidayRun alt) (holiday_agrees alt)
    ⟨sampleCounty alt,false,[⟨true,61200,none⟩,⟨false,61200,some 57600⟩,⟨false,64800,none⟩]⟩

def initialFireZips : List Nat :=
  [90019,90041,90049,90066,90265,90272,90290,90402,91001,91040,91104,91106,91107,93535,93536]

def additionalFireZips : List Nat := [91024,91103,91367]

inductive FirePaymentPlan where
  | escape4837point5 | chapterAt4186 | other | none
  deriving Repr, DecidableEq, ToJson, FromJson

structure FireProperty where
  propertyZIP : Nat
  taxesPaidThroughImpoundAccount : Bool
  thisTaxDelinquentOnJanuary6 : Bool
  plan : FirePaymentPlan
  requiredPlanPaymentsAllMadeByJanuary7 : Bool
  deriving Repr, ToJson, FromJson

/-- N-10-25 ¶¶1,3,4 and N-17-25 govern charges due in 2025.
    A different property's ZIP or the mailing ZIP is irrelevant. -/
def fireCancellation (x : FireProperty) (chargeDay : Int) : Bool :=
  let qualifying := x.plan == .escape4837point5 || x.plan == .chapterAt4186
  1 ≤ chargeDay && chargeDay ≤ 365 && !x.taxesPaidThroughImpoundAccount &&
    (initialFireZips ++ additionalFireZips).contains x.propertyZIP &&
    (!x.thisTaxDelinquentOnJanuary6 || (qualifying && x.requiredPlanPaymentsAllMadeByJanuary7))

def suspendedIn2025 (x : FireProperty) (d : Int) : Prop :=
  (x.propertyZIP ∈ additionalFireZips ∨ x.propertyZIP ∈ initialFireZips) ∧
    ¬x.taxesPaidThroughImpoundAccount ∧ d > 0 ∧ d < 366 ∧
    (x.thisTaxDelinquentOnJanuary6 → x.requiredPlanPaymentsAllMadeByJanuary7 ∧
       x.plan ∈ [FirePaymentPlan.chapterAt4186,.escape4837point5])

theorem cancellation_agrees (x : FireProperty) (day : Int) :
    fireCancellation x day = true ↔ suspendedIn2025 x day := by
  simp [fireCancellation,suspendedIn2025]; grind

def fireExample : FireProperty := ⟨91367,false,false,.none,false⟩

theorem later_order_impound_and_existing_plan :
    fireCancellation fireExample 344 = true ∧
    fireCancellation {fireExample with taxesPaidThroughImpoundAccount := true} 344 = false ∧
    fireCancellation {fireExample with thisTaxDelinquentOnJanuary6 := true} 100 = false ∧
    fireCancellation ⟨91103,false,true,.chapterAt4186,true⟩ 100 = true ∧
    fireCancellation fireExample 465 = false ∧
    nextCutoff false 100 [⟨true,61200,none⟩,⟨false,64800,some 63000⟩] = some ⟨101,63000⟩ ∧
    nextCutoff false 100 [⟨true,61200,none⟩,⟨false,64800,some 61199⟩,openCounty,openCounty,openCounty] =
      some ⟨104,61200⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
