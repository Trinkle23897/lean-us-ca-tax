import TaxLaw.CheckCorporateSalesDates
import TaxLaw.LastDayInternationalOwner
import TaxLaw.TestedCompanies
import TaxLaw.ForeignInclusions

namespace TaxLaw.CheckCorporate.ForeignCompanyDates
open Lean StatutoryCheck
open California (Date)

namespace PriorDividend

open Overseas
structure Facts where
  cfcYearBegan : Date
  cfcYearEnded : Date
  dividend : ReceivedByOther
  ownedTheseDividendSharesByJune28InCFCYear : Bool
  determinedAndDocumented : Bool
  capBeforeThisDividend : Nat
  deriving Repr, ToJson, FromJson
def grandfather (x : Facts) :=
  x.cfcYearEnded.stamp < 20250628 || x.ownedTheseDividendSharesByJune28InCFCYear
def changed (x : Facts) := !(grandfather x && x.dividend.date.stamp ≤ 20250628)
def Caught (x : Facts) :=
  x.dividend.date.stamp > 20250628 ∨
  (x.cfcYearEnded.stamp ≥ 20250628 ∧ ¬x.ownedTheseDividendSharesByJune28InCFCYear)
theorem covered (x : Facts) : changed x ↔ Caught x := by
  simp [changed,grandfather,Caught]; grind

def valid (x : Facts) : Bool :=
  x.cfcYearBegan.valid && x.cfcYearBegan.year ≤ 2025 && x.cfcYearEnded.valid &&
    2025 ≤ x.cfcYearEnded.year && x.cfcYearEnded.year ≤ 2026 && x.dividend.date.valid &&
    x.cfcYearBegan.stamp ≤ x.dividend.date.stamp && x.dividend.date.stamp ≤ x.cfcYearEnded.stamp &&
    x.cfcYearEnded.year ≤ x.cfcYearBegan.year + 1 &&
    (!changed x || (x.determinedAndDocumented && x.dividend.taxableIncreaseDocumented ≤ x.dividend.amount))

def missing := "One pre-amendment CFC year, date and documented taxable increase under Notice 2025-75"

def result (x : Facts) : Nat :=
  min x.capBeforeThisDividend (reductionAllowed (grandfather x) x.dividend)

def Terms (x : Facts) (z : Nat) : Prop :=
  let possible := min x.dividend.amount x.capBeforeThisDividend
  (Caught x ∧ z = min possible x.dividend.taxableIncreaseDocumented) ∨
    (¬Caught x ∧ z = possible)

theorem effect (x : Facts) (z : Nat) : result x = z ↔ Terms x z := by
  simp only [result,Terms,←covered,changed,reductionAllowed]; grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true (changed x) (result x))

def Law (x : Facts) (y : Outcome Nat) :=
  Supported (valid x) missing
    (Determination True (Caught x) (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Nat) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (covered x) (effect x) y

def regime : Rule := rule Law run agrees ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,⟨⟨2025,6,28⟩,25000,7000⟩,false,true,20000⟩
theorem same_day_sale :
    let x : Facts := ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,⟨⟨2025,6,28⟩,200,0⟩,false,true,140⟩
    run x = .special 0 ∧ run {x with ownedTheseDividendSharesByJune28InCFCYear := true} = .ordinary 140 ∧
    run {x with determinedAndDocumented := false} = .needs missing := by decide +kernel

end PriorDividend


namespace Inclusion

open Overseas
structure Facts where
  testedCompanies : List Tested
  tax959a : Nat
  prior951AInclusion : Bool
  shareholderYearEndOfInclusion : Date
  deriving Repr, ToJson, FromJson
structure Result where
  gilti : Nat
  assessedTaxBefore80Percent : Nat
  deemedPaidForTestedIncome : Nat
  distributionTaxRemainingBefore901904 : Nat
  deriving Repr, DecidableEq, ToJson

def valid (x : Facts) : Bool :=
  x.shareholderYearEndOfInclusion.valid && x.shareholderYearEndOfInclusion.year ≤ 2025

def missing := "US shareholder taxable year-end of the distributed PTEP layer"

def result (x : Facts) : Result :=
  let v := deemed true (aggregate x.testedCompanies)
  ⟨v.inclusion,v.gross,v.creditBeforeLimit,
    creditOnPTEP x.shareholderYearEndOfInclusion x.prior951AInclusion x.tax959a⟩

def Terms (x : Facts) (z : Result) : Prop :=
  let pool := aggregate x.testedCompanies
  z.gilti + min (exemptYield pool) (pool.positive - pool.loss) = pool.positive - pool.loss ∧
  z.assessedTaxBefore80Percent = DRD.ratio z.gilti pool.positive pool.allocableTax ∧
  z.deemedPaidForTestedIncome = DRD.ratio 8 10 z.assessedTaxBefore80Percent ∧
  (if ¬x.prior951AInclusion ∨ x.shareholderYearEndOfInclusion.stamp ≤ 20250628
   then z.distributionTaxRemainingBefore901904 = x.tax959a
   else z.distributionTaxRemainingBefore901904 = DRD.ratio 9 10 x.tax959a)

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  cases z
  simp [result,Terms,deemed,creditOnPTEP,low2025,netIncome]
  grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨[⟨110000,300000,15000,5000,14000⟩,⟨-20000,0,0,0,0⟩],2000,true,⟨2025,6,29⟩⟩


end Inclusion


namespace GrossDividend

open Listed

def valid (x : Deemed) : Bool :=
  x.year == 2025 || x.year == 2026

def missing := "US domestic corporation tax year beginning in 2025 or 2026"

def result (x : Deemed) : Nat :=
  grossUp x

def Terms (x : Deemed) (z : Nat) : Prop :=
  z = x.a + x.dBeforeLimit + (if x.year ≤ 2025 then x.b else 0)

theorem effect (x : Deemed) (z : Nat) : result x = z ↔ Terms x z := by
  simp [result,Terms,grossUp,afterChange,beforeChange]; grind

def run (x : Deemed) :=
  requireFacts (valid x) missing
    (assess (x.domesticElectingForeignCredit && !x.section245or245A) (x.year == 2026) (result x))

def Law (x : Deemed) (y : Outcome Nat) :=
  Supported (valid x) missing
    (Determination (x.domesticElectingForeignCredit ∧ ¬x.section245or245A) (x.year = 2026) (Terms x) y) y

theorem agrees (x : Deemed) (y : Outcome Nat) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨2025,true,false,3000,500,8000⟩


end GrossDividend


namespace LookThrough

inductive Category where
  | dividend | interestOrFactoring | rent | royalty | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure Facts where
  cfcStart : Date
  relatedCfcPayer : Bool
  receipt : Category
  amountNotFromSubpartFOrECI : Nat
  deficitPartOfThatAmount : Nat
  deriving Repr, ToJson, FromJson

def valid (x : Facts) : Bool :=
  salesYear x.cfcStart && x.deficitPartOfThatAmount ≤ x.amountNotFromSubpartFOrECI

def missing := "Amount otherwise covered, including any §952(c) deficit overlap"

def result (x : Facts) : Nat :=
  x.amountNotFromSubpartFOrECI - if x.receipt == .dividend then 0 else x.deficitPartOfThatAmount

def Terms (x : Facts) (z : Nat) : Prop :=
  z + (if x.receipt = .dividend then 0 else min x.amountNotFromSubpartFOrECI x.deficitPartOfThatAmount) =
    x.amountNotFromSubpartFOrECI

theorem effect (x : Facts) (z : Nat) : result x = z ↔ Terms x z := by
  unfold result Terms
  grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess (x.relatedCfcPayer && x.receipt != Category.other) false (result x))

def Law (x : Facts) (y : Outcome Nat) :=
  Supported (valid x) missing
    (Determination (x.receipt ≠ .other ∧ x.relatedCfcPayer) False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Nat) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp [and_comm]) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨⟨2025,12,1⟩,true,.rent,28000,9000⟩


end LookThrough


namespace Attribution

open Overseas
structure Facts where
  foreignYearBegan : Date
  eligibleUSPerson : Bool
  downwardIncluded : Equity
  chainOfActualInterests : List Markets.Fraction
  deriving Repr, ToJson, FromJson
structure Result where
  blockForeignDownwardAttribution : Bool
  meetsOrdinaryUSShareholderTest : Bool
  actualShares : Nat
  denominator : Nat
  special951BApplies : Bool
  deriving Repr, DecidableEq, ToJson

def valid (x : Facts) : Bool :=
  salesYear x.foreignYearBegan && shareOK x.downwardIncluded &&
    !x.chainOfActualInterests.isEmpty && x.chainOfActualInterests.all Markets.Fraction.valid

def missing := "2025 CFC start, unions under §§318 and 958(b), and separate actual interests"

def result (x : Facts) : Result :=
  let actual := chain x.chainOfActualInterests
  ⟨!ordinaryDownward x.foreignYearBegan false,
   x.eligibleUSPerson && ownsTenth x.downwardIncluded,actual.owned,actual.total,
   foreignControlled x.foreignYearBegan x.eligibleUSPerson false x.downwardIncluded⟩

def Terms (x : Facts) (z : Result) : Prop :=
  (z.blockForeignDownwardAttribution ↔ x.foreignYearBegan.year > 2025) ∧
  (z.meetsOrdinaryUSShareholderTest ↔ x.eligibleUSPerson ∧ ownsTenth x.downwardIncluded) ∧
  z.actualShares = (chain x.chainOfActualInterests).owned ∧ z.denominator = (chain x.chainOfActualInterests).total ∧
  (z.special951BApplies ↔ x.foreignYearBegan.year ≥ 2026 ∧ x.eligibleUSPerson ∧ controlled x.downwardIncluded)

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  cases z; simp [result,Terms,ordinaryDownward,foreignControlled]; grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨⟨2025,12,31⟩,true,percentOwned 60,[⟨1,10⟩,⟨1,2⟩]⟩
theorem pre_restoration (x : Facts) (year : x.foreignYearBegan.year = 2025) :
    (result x).blockForeignDownwardAttribution = false ∧
    (result x).special951BApplies = false := by simp [result,foreignControlled,ordinaryDownward,year]

end Attribution

namespace NewRegime
def run (d : Date) : Outcome Unit := requireFacts (salesYear d) salesYearGap
  (assess (d.stamp ≥ 20260101) false ())
def Law (d : Date) (y : Outcome Unit) := Supported (salesYear d) salesYearGap
  (d.stamp < 20260101 ∧ y = .outside) y
theorem agrees (d : Date) (y : Outcome Unit) : run d = y ↔ Law d y := by
  by_cases h : salesYear d
  · have last : d.stamp < 20260101 := by simp [salesYear] at h; omega
    simp [run,Law,h,requireFacts,Supported,last,show ¬d.stamp ≥ 20260101 by omega,assess,eq_comm]
  · simp [run,Law,h,requireFacts,Supported,eq_comm]
def regime := rule Law run agrees ⟨2025,12,31⟩
end NewRegime
end TaxLaw.CheckCorporate.ForeignCompanyDates
