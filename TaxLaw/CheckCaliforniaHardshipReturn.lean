import TaxLaw.CheckCaliforniaCalendarPowers
import TaxLaw.BusinessDays

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

/-- Units are dollars and a multiplier in thousandths. Test the
    operative threshold before rounding to the nearest hundred. -/
def indexedLimit (current factor : Nat) : Nat :=
  let raw := current * factor
  if raw < 1000 * (max current 2300 + 100) then current
  else 100 * ((raw + 50000)/100000)

def nextOperative (current factor next : Nat) : Prop :=
  let raw := factor * current
  let exceeds := raw ≥ 2400000 ∧ raw ≥ 1000*current + 100000
  (¬exceeds ∧ next = current) ∨
    (exceeds ∧ next % 100 = 0 ∧ 1000*next ≤ raw+50000 ∧ raw < 1000*next+50000)

theorem operative_agrees (current factor n : Nat) :
    indexedLimit current factor = n ↔ nextOperative current factor n := by
  unfold indexedLimit nextOperative
  rw [Nat.mul_comm factor current]
  simp only
  split <;> omega

inductive SeizureType where
  | levy | noticeToWithhold | otherSeizure
  deriving Repr, DecidableEq, ToJson, FromJson

inductive HardshipFinding where
  | payer | spouse | dependent | otherFamilyMember | none
  deriving Repr, DecidableEq, ToJson, FromJson

structure HardshipCase where
  account : Account
  evaluation : Date
  instrument : SeizureType
  seized : Bool
  fromJeopardyDetermination : Bool
  ultimateCollectionStillInJeopardy : Bool
  underlyingDebtCents : Nat
  costOfSaleCents : Nat
  writtenExemptionsNoticeGiven : Bool
  advocateFoundHealthOrWelfareThreatTo : HardshipFinding
  unreturnedFundsFromThisReceiptCents : Nat
  received : Option Date
  refundedToPayerInSameMonthlyPeriod : Nat
  /-- Verify against the administering agency's preceding fiscal-year publication. -/
  operative2024to2025Dollars : Nat
  deriving Repr, ToJson, FromJson

def hardship (p : Account) (x : HardshipCase) : Bool :=
  let f := x.advocateFoundHealthOrWelfareThreatTo
  p != .motorFuel && f != .none && (f != .otherFamilyMember || (p != .oil && p != .diesel))

def healthThreat (p : Account) (x : HardshipCase) : Prop :=
  let f := x.advocateFoundHealthOrWelfareThreatTo
  p ≠ .motorFuel ∧ (f = .payer ∨ f = .spouse ∨ f = .dependent ∨ (p ∉ [Account.diesel,.oil] ∧ f = .otherFamilyMember))

theorem threat_agrees (p : Account) (x : HardshipCase) : hardship p x = true ↔ healthThreat p x := by
  unfold hardship healthThreat
  cases x.advocateFoundHealthOrWelfareThreatTo <;> simp; grind

def canReturnHardship (p : Account) (x : HardshipCase) : Bool :=
  x.received.any fun d => d.stamp ≤ x.evaluation.stamp &&
    if x.fromJeopardyDetermination then
      p != .motorFuel && x.seized && !x.ultimateCollectionStillInJeopardy
    else hardship p x && x.instrument != .otherSeizure && civilDay x.evaluation ≤ civilDay d + 90

def fundsReturnable (p : Account) (x : HardshipCase) : Prop :=
  ∃ d, x.received = some d ∧ d.stamp ≤ x.evaluation.stamp ∧
    ((¬x.fromJeopardyDetermination ∧ healthThreat p x ∧ civilDay x.evaluation - civilDay d ≤ 90 ∧
      (x.instrument = .levy ∨ x.instrument = .noticeToWithhold)) ∨
     (x.fromJeopardyDetermination ∧ p ≠ .motorFuel ∧ x.seized ∧ ¬x.ultimateCollectionStillInJeopardy))

theorem mayReturn_agrees (p : Account) (x : HardshipCase) :
    canReturnHardship p x = true ↔ fundsReturnable p x := by
  unfold canReturnHardship fundsReturnable
  cases x.received <;> cases x.instrument <;> simp [threat_agrees] <;> grind

structure HardshipOptions where
  authorityMustReleaseForExcessExpense : Bool
  saleBlockedPendingWrittenExemptionNotice : Bool
  advocateMayOrderRelease : Bool
  march1CalculationForJuly2025Dollars : Option Nat
  advocateMayOrderReturnUpToCents : Nat
  deriving Repr, DecidableEq, ToJson

def hardshipRun (p : Account) (x : HardshipCase) : Outcome HardshipOptions :=
  let standard := !x.fromJeopardyDetermination && x.instrument != .otherSeizure
  let previous := x.operative2024to2025Dollars
  let next := indexedLimit previous 1033
  let limit := if x.evaluation.month ≥ 7 then next else previous
  let room := limit * 100 - x.refundedToPayerInSameMonthlyPeriod
  let returned := if canReturnHardship p x then min room x.unreturnedFundsFromThisReceiptCents else 0
  recordWhen (x.account == p && x.evaluation.year == 2025)
    (x.evaluation.valid && (p == .motorFuel ||
      (previous ≥ 2300 && previous%100 == 0 && x.received.all Date.valid &&
       (x.unreturnedFundsFromThisReceiptCents == 0 || x.received.isSome))))
    "Operative fiscal-year amount and levy receipt dates"
    ⟨standard && x.costOfSaleCents > x.underlyingDebtCents,
     x.seized && !x.fromJeopardyDetermination && !x.writtenExemptionsNoticeGiven,
     standard && hardship p x,if p == .motorFuel then none else some next,returned⟩

def greatestReturn (p : Account) (x : HardshipCase) (cap cents : Nat) : Prop :=
  let used := x.refundedToPayerInSameMonthlyPeriod
  let funds := x.unreturnedFundsFromThisReceiptCents
  (¬fundsReturnable p x ∧ cents = 0) ∨
  (fundsReturnable p x ∧ ((cap*100 ≤ used ∧ cents = 0) ∨
    (used < cap*100 ∧ used+cents ≤ cap*100 ∧ cents ≤ funds ∧ (used+cents = cap*100 ∨ cents = funds))))

theorem greatest_agrees (p : Account) (x : HardshipCase) (limit n : Nat) :
    (if canReturnHardship p x then min (limit*100-x.refundedToPayerInSameMonthlyPeriod)
      x.unreturnedFundsFromThisReceiptCents else 0) = n ↔ greatestReturn p x limit n := by
  simp only [greatestReturn,← mayReturn_agrees]
  cases canReturnHardship p x <;> simp <;> omega

def hardshipLaw (p : Account) (x : HardshipCase) : Outcome HardshipOptions → Prop :=
  let previous := x.operative2024to2025Dollars
  let standard := (x.instrument = .levy ∨ x.instrument = .noticeToWithhold) ∧ ¬x.fromJeopardyDetermination
  recordLaw (x.evaluation.year = 2025 ∧ x.account = p)
    (x.evaluation.valid ∧ (p ≠ .motorFuel → previous%100 = 0 ∧ 2300 ≤ previous ∧
      (∀ d, x.received = some d → d.valid) ∧ (x.received = none → x.unreturnedFundsFromThisReceiptCents = 0)))
    "Operative fiscal-year amount and levy receipt dates" fun r =>
      (r.authorityMustReleaseForExcessExpense ↔ x.underlyingDebtCents < x.costOfSaleCents ∧ standard) ∧
      (r.saleBlockedPendingWrittenExemptionNotice ↔ ¬x.writtenExemptionsNoticeGiven ∧ x.seized ∧ ¬x.fromJeopardyDetermination) ∧
      (r.advocateMayOrderRelease ↔ healthThreat p x ∧ standard) ∧
      ∃ next, nextOperative previous (1000+33) next ∧
        r.march1CalculationForJuly2025Dollars = (if p = .motorFuel then none else some next) ∧
        greatestReturn p x (if x.evaluation.month < 7 then previous else next) r.advocateMayOrderReturnUpToCents

theorem hardship_agrees (p : Account) (x : HardshipCase) (y : Outcome HardshipOptions) :
    hardshipRun p x = y ↔ hardshipLaw p x y := by
  apply record_agrees
  · simp [and_comm]
  · cases x.received <;> simp <;> grind
  · rintro ⟨a,b,c,d,n⟩
    rw [HardshipOptions.mk.injEq,bool_equivalence _ a,bool_equivalence _ b,bool_equivalence _ c]
    simp only [← operative_agrees,← greatest_agrees,← threat_agrees]
    cases x.instrument <;> simp <;> grind

def hardshipSample (p : Account) : HardshipCase :=
  ⟨p,⟨2025,7,1⟩,.levy,true,false,false,10000,10001,false,.payer,30000,
    some ⟨2025,4,2⟩,210000,2300⟩

def hardshipRule (p : Account) : Rule :=
  rule (hardshipLaw p) (hardshipRun p) (hardship_agrees p) (hardshipSample p)

theorem jeopardy_relief_and_cap :
    let x := hardshipSample .sales
    hardshipRun .sales x = .ordinary ⟨true,true,true,some 2300,20000⟩ ∧
    hardshipRun .sales {x with
      instrument := .otherSeizure, fromJeopardyDetermination := true
      ultimateCollectionStillInJeopardy := true} = .ordinary ⟨false,false,false,some 2300,0⟩ ∧
    hardshipRun .sales {x with instrument := .otherSeizure, fromJeopardyDetermination := true} =
      .ordinary ⟨false,false,false,some 2300,20000⟩ ∧
    hardshipRun .sales {x with received := some ⟨2025,4,1⟩} =
      .ordinary ⟨true,true,true,some 2300,0⟩ ∧
    indexedLimit 2500 1039 = 2500 ∧ indexedLimit 2500 1040 = 2600 := by decide +kernel

end TaxLaw.CheckCalifornia
