import TaxLaw.CheckCorporateSalesDates
import TaxLaw.ForeignCompanyClosingMonth
import TaxLaw.ExportIncome2025
import TaxLaw.CreditExceptionsUnderBEAT

namespace TaxLaw.CheckCorporate.CompanyTaxYears
open Lean StatutoryCheck
open California (Date)

namespace Monthly

open CorporateEarningsLaw
structure Result where
  closes : Date
  priorElectionUsed : Bool
  forcedChangeWithConsentAndAllocation : Bool
  deriving Repr, DecidableEq, ToJson

def common (x : ClosingMonths) := (holderMonths x).length == 1
def month (x : ClosingMonths) :=
  if common x then (holderMonths x).headD 0 else x.prescribedMonthIfNoCommonYear.getD 0

def specified (x : ClosingMonths) := x.foreignAndCFCForSomePurpose && !(majorityHolders x).isEmpty
def monthEarlier (m : Nat) := if m == 1 then 12 else m-1
def deferred (x : ClosingMonths) := x.oneMonthElection && x.first.stamp ≤ 20251130

def valid (x : ClosingMonths) : Bool :=
  yearOwnershipOK x && (!specified x ||
    (validCloseMonth (month x) && (!deferred x || common x)))

def missing := "Shareholder testing-day interests, common or prescribed month and deferral election facts"

def result (x : ClosingMonths) : Result :=
  let d := deferred x
  ⟨nextClosingDate x.first (if d then monthEarlier (month x) else month x), d,
    !d && x.oneMonthElection && x.specifiedNovember30AndFirstYearThereafter⟩

def Terms (x : ClosingMonths) (z : Result) : Prop :=
  (z.priorElectionUsed ↔ x.first.stamp ≤ 20251130 ∧ x.oneMonthElection) ∧
    (if z.priorElectionUsed then z.closes = nextClosingDate x.first (monthEarlier (month x))
     else z.closes = nextClosingDate x.first (month x)) ∧
    (z.forcedChangeWithConsentAndAllocation ↔ x.first.stamp > 20251130 ∧
      x.oneMonthElection ∧ x.specifiedNovember30AndFirstYearThereafter)

theorem effect (x : ClosingMonths) (z : Result) : result x = z ↔ Terms x z := by
  cases z; simp [result,Terms,deferred]; grind

def run (x : ClosingMonths) :=
  requireFacts (valid x) missing
    (assess (specified x) (deferred x) (result x))

def Law (x : ClosingMonths) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination (x.foreignAndCFCForSomePurpose ∧ majorityHolders x ≠ []) (x.oneMonthElection ∧ x.first.stamp ≤ 20251130) (Terms x) y) y

theorem agrees (x : ClosingMonths) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp [specified]) (by simp [deferred]) (effect x) y

def regime : Rule := rule Law run agrees (christmasClosing 2025 5001)
theorem short_december :
    run (christmasClosing 2024 5001) = .special ⟨⟨2025,11,30⟩,true,false⟩ ∧
    run (christmasClosing 2025 5001) = .ordinary ⟨⟨2025,12,31⟩,false,true⟩ ∧
    run (christmasClosing 2025 5000) = .outside := by decide +kernel

end Monthly


namespace ForeignSales

open CorporateEarningsLaw

theorem disposition (r : ExportReceipt) : barredSale r ↔ r.kind = .property ∧
    (∃ d, r.disposition = some d ∧ d.stamp > 20250616) ∧
    r.asset ≠ .ordinary ∧ ¬r.secretaryException := by
  cases h : r.disposition <;> simp [barredSale,h,DRD.juneException] <;> grind

def valid (x : ExportYear) : Bool :=
  eligibleYear x && salesYear x.begins

def missing := "2025 tax year, receipts and §250 allocations"

def result (x : ExportYear) : DRD.Provisional :=
  DRD.initial250 (former250 x)

def Terms (x : ExportYear) (z : DRD.Provisional) : Prop :=
  let net := eligibleNet x
  z.deemedIncome + min net (DRD.ratio 1 10 (tangibleInvestment x)) = net ∧
  z.fdii = DRD.ratio (min net (offshoreNet x)) net z.deemedIncome ∧
  (z.retainedFDII,z.retainedGILTI) = DRD.limited z.fdii (testedIncome x) x.taxableWithout250.toNat ∧
  z.fdiiDeduction = DRD.ratio 3 8 z.retainedFDII ∧
  z.giltiDeduction = DRD.ratio 1 2 (z.retainedGILTI + x.grossup78On951A)

theorem effect (x : ExportYear) (z : DRD.Provisional) : result x = z ↔ Terms x z := by
  cases z
  simp [result,Terms,DRD.initial250,former250]
  grind

def run (x : ExportYear) :=
  requireFacts (valid x) missing
    (assess x.domesticEligibleCorporation false (result x))

def Law (x : ExportYear) (y : Outcome DRD.Provisional) :=
  Supported (valid x) missing
    (Determination x.domesticEligibleCorporation False (Terms x) y) y

theorem agrees (x : ExportYear) (y : Outcome DRD.Provisional) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines Iff.rfl (by simp) (effect x) y

def regime : Rule := rule Law run agrees (sampleExport 17)


end ForeignSales


namespace Loss

structure Facts where
  taxableBefore172And199AAfter250 : Int
  deduction250 : Nat
  pre2018 : Nat
  post2017 : Nat
  deriving Repr, ToJson, FromJson


def result (x : Facts) : Nat :=
  let base := (x.taxableBefore172And199AAfter250 + x.deduction250).toNat
  x.pre2018 + min x.post2017 ((base-x.pre2018)*80/100)

def Terms (x : Facts) (z : Nat) : Prop :=
  let taxable := x.taxableBefore172And199AAfter250 + x.deduction250
  let limit := (taxable - x.pre2018).toNat * 4 / 5
  z = x.pre2018 + min limit x.post2017

theorem effect (x : Facts) (z : Nat) : result x = z ↔ Terms x z := by
  unfold result Terms; dsimp; omega

def run (x : Facts) :=
  assess true false (result x)

def Law (x : Facts) (y : Outcome Nat) :=
  Determination True False (Terms x) y

theorem agrees (x : Facts) (y : Outcome Nat) : run x = y ↔ Law x y := by
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨70000,15000,5000,90000⟩


end Loss


namespace ForeignLimit

structure Facts where
  section951ACategoryForeignIncome : Nat
  directlyAllocableIncluding250 : Nat
  apportionedInterestAndResearch : Nat
  otherApportioned : Nat
  worldwideTaxable : Nat
  chapterOneTax : Nat
  otherwiseCreditable : Nat
  deriving Repr, ToJson, FromJson
structure Result where
  netCategory : Nat
  allowedInCategory : Nat
  newlySourcedInventoryUnder904b6 : Nat
  deriving Repr, DecidableEq, ToJson

def valid (x : Facts) : Bool :=
  x.worldwideTaxable > 0

def missing := "Positive worldwide taxable income after all adjustments"

def result (x : Facts) : Result :=
  let net := x.section951ACategoryForeignIncome - x.directlyAllocableIncluding250 -
    x.apportionedInterestAndResearch - x.otherApportioned
  ⟨net,min x.otherwiseCreditable (DRD.ratio (min x.worldwideTaxable net) x.worldwideTaxable x.chapterOneTax),0⟩

def Terms (x : Facts) (z : Result) : Prop :=
  z.netCategory = x.section951ACategoryForeignIncome -
      (x.apportionedInterestAndResearch+x.otherApportioned+x.directlyAllocableIncluding250) ∧
    z.allowedInCategory = min (DRD.ratio (min x.worldwideTaxable z.netCategory)
        x.worldwideTaxable x.chapterOneTax) x.otherwiseCreditable ∧
    z.newlySourcedInventoryUnder904b6 = 0

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  cases z; simp [result,Terms]; grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨120000,45000,15000,10000,400000,84000,16000⟩


end ForeignLimit

namespace Erosion
open MinimumLaw
def gaps := "2025 group, withholding, payment classification and credit amounts"
def run (x : Allowances) := finding gaps (beat2025 x)
def Liability (x : Allowances) (z : Alt.ErosionResult) :=
  let c := omitCredits x
  Alt.erosionCase c ∧ c.allowedChapterCredits + protectedCredits x =
    x.beforeRemovingProtectedCredits.allowedChapterCredits ∧
  z = Alt.eroding c ∧ z.tax + z.protected42_45_48 = z.without42_45_48 ∧
  (z.subject = false → z.tax = 0) ∧
  z.rateBps = (if c.bankDealerRulesAfterExceptions then 1100 else 1000)
def Law (x : Allowances) := Finding gaps (Liability x)
theorem agrees (x : Allowances) (y : Outcome Alt.ErosionResult) : run x = y ↔ Law x y := by
  apply found _ y
  intro v
  have t := regular_tax_for_BEAT x v
  have h : (Alt.eroding (omitCredits x)).rateBps =
      if (omitCredits x).bankDealerRulesAfterExceptions then 1100 else 1000 := by
    simp [Alt.eroding,Alt.rate59A]; split <;> simp
  unfold Liability
  grind
def regime := rule Law run agrees (protectedBill 1500 true)
end Erosion

namespace AFSI

structure Facts where
  yearBegan : Date
  bookIncome : Int
  depreciationOn168 : Nat
  allowed167On168 : Nat
  drillingDepletion : Nat
  allowedIDC : Nat
  otherRequiredAdjustments : Int
  deriving Repr, ToJson, FromJson

def valid (x : Facts) : Bool :=
  x.yearBegan.valid && (x.yearBegan.year == 2025 || x.yearBegan.year == 2026)

def missing := "2025 or 2026 start of the corporation tax year"

def result (x : Facts) : Int :=
  x.bookIncome + x.otherRequiredAdjustments + x.depreciationOn168 - x.allowed167On168 +
    (if x.yearBegan.stamp > 20251231 then (x.drillingDepletion : Int) - x.allowedIDC else 0)

def Terms (x : Facts) (z : Int) : Prop :=
  let book := x.bookIncome + x.depreciationOn168 + x.otherRequiredAdjustments
  (x.yearBegan.stamp ≤ 20251231 ∧ z + x.allowed167On168 = book) ∨
    (x.yearBegan.stamp > 20251231 ∧ z + x.allowed167On168 + x.allowedIDC = book + x.drillingDepletion)

theorem effect (x : Facts) (z : Int) : result x = z ↔ Terms x z := by
  unfold result Terms; grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Int) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Int) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨⟨2025,12,1⟩,150000,10000,80000,5000,22000,0⟩


end AFSI

end TaxLaw.CheckCorporate.CompanyTaxYears
