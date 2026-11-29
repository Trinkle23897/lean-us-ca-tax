import TaxLaw.ChapterPosting
namespace TaxLaw.EnterpriseLaw
open Lean
-- Chapter 2 *measured* franchise tax excludes the period's
-- income from Chapter 3. Minimum-only liability can instead
-- give an offset. A move from Chapter 2 takes effect next year.
structure Transfer where
   yearOfChange2To3 : Nat
   assessedYear : Nat
   deriving Repr,ToJson,FromJson
def venueFor (x : Transfer) : Option Nat :=
   if x.assessedYear < x.yearOfChange2To3 then none
   else some (if x.assessedYear = x.yearOfChange2To3 then 2 else 3)
theorem in_year_of_change (x : Transfer) (z : Nat) :
   venueFor x = some z ↔ (z = 2 ∧ x.assessedYear = x.yearOfChange2To3) ∨
                         (z = 3 ∧ x.assessedYear > x.yearOfChange2To3) := by
   unfold venueFor;grind
structure Credit where
   grossChapter3 : Nat
   chapter2 : Nat
   sameTaxpayerSamePeriod : Bool
   deriving Repr,ToJson,FromJson
def offsetChapter2 (x : Credit) := x.grossChapter3 - if x.sameTaxpayerSamePeriod then x.chapter2 else 0
def Offset (x : Credit) (left : Nat) :=
  (¬x.sameTaxpayerSamePeriod ∧ left = x.grossChapter3) ∨
   (x.sameTaxpayerSamePeriod ∧ left+x.chapter2 = max x.chapter2 x.grossChapter3)
theorem no_duplicate_period (x : Credit) (r : Nat) :
   some (offsetChapter2 x) = some r ↔ Offset x r := by
   unfold offsetChapter2 Offset
   cases x.sameTaxpayerSamePeriod <;> simp <;> omega
structure SourceProfit where
  yearEnds : MeasuringYear
  isBank : Bool
  measuredUnderChapter2SamePeriod : Bool
  changeToChapter3ThisYear : Bool
  taxableCaliforniaSourceOnAndAfter1937 : Nat
  ch2TaxOnSamePeriod : Nat
  deriving Repr,ToJson,FromJson
def sourcePeriod (x : SourceProfit) :=
   !x.isBank && !x.measuredUnderChapter2SamePeriod && !x.changeToChapter3ThisYear &&
   1937 ≤ x.yearEnds.ends.year
structure NetSource where
   ordinaryRateApplied : Rate
   chapter3BeforeOffset : Nat
   chapter3AfterOffset : Nat
   bothChapters : Nat
   deriving Repr,DecidableEq,ToJson
def stateIncome (x : SourceProfit) : Option (Option NetSource) :=
  (rateFor false x.yearEnds).map fun p =>
    if sourcePeriod x then
       let due := onIncome x.taxableCaliforniaSourceOnAndAfter1937 p.basisPoints
       let extra := offsetChapter2 ⟨due,x.ch2TaxOnSamePeriod,true⟩
       some ⟨p,due,extra,x.ch2TaxOnSamePeriod+extra⟩
    else none
def ChapterThree (x : SourceProfit) (z : Option NetSource) :=
  let can := ¬x.isBank ∧ ¬x.measuredUnderChapter2SamePeriod ∧
                   ¬x.changeToChapter3ThisYear ∧ 1937 ≤ x.yearEnds.ends.year
  ∃ p, RateApplies false x.yearEnds p ∧
    ((¬can ∧ z = none) ∨ (can ∧ ∃ n, z = some n ∧ n.ordinaryRateApplied = p ∧
       n.chapter3BeforeOffset = onIncome x.taxableCaliforniaSourceOnAndAfter1937 p.basisPoints ∧
       n.bothChapters = max x.ch2TaxOnSamePeriod n.chapter3BeforeOffset ∧
       x.ch2TaxOnSamePeriod+n.chapter3AfterOffset = n.bothChapters))
theorem taxable_state_sources (x : SourceProfit) (v : Option NetSource) :
    stateIncome x = some v ↔ ChapterThree x v := by
  simp only [ChapterThree,stateIncome,←selected_rate]
  cases v with
  | none => cases rateFor false x.yearEnds <;> simp [sourcePeriod]
  | some c => cases c;cases rateFor false x.yearEnds <;> simp [sourcePeriod,offsetChapter2];grind
end TaxLaw.EnterpriseLaw
