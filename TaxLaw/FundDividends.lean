import TaxLaw.FundPortfolio

namespace TaxLaw.Funds
open Lean SourceReading
open California (Date)

structure Spill where
  declaration : Date
  returnDueWithExtension : Date
  payment : Date
  firstAfterDeclaration : Date
  eligiblePaid : Nat
  specifiedOnReturn : Nat
  deemedDecemberOnRecordDateRule : Bool
  deriving Repr, ToJson, FromJson

def validSpill (s : Spill) :=
  s.declaration.valid && s.returnDueWithExtension.valid && s.payment.valid &&
    s.firstAfterDeclaration.valid && s.returnDueWithExtension.year == 2026 &&
    s.declaration.year ≥ 2025 && s.payment.year == 2026 &&
    s.declaration.stamp ≤ s.payment.stamp &&
    s.declaration.stamp ≤ s.firstAfterDeclaration.stamp &&
    s.specifiedOnReturn ≤ s.eligiblePaid &&
    (!s.deemedDecemberOnRecordDateRule ||
      (s.declaration.stamp ≥ 20251001 && s.declaration.year == 2025 && s.payment.month == 1))
def inTime (reit : Bool) (s : Spill) :=
  let limit := s.returnDueWithExtension.stamp
  s.payment.stamp ≤ s.firstAfterDeclaration.stamp &&
    (if reit then s.declaration.stamp < limit else s.declaration.stamp ≤ max 20260915 limit)

def previousYear (reit : Bool) (s : Spill) :=
  if !validSpill s then 0 else if s.deemedDecemberOnRecordDateRule then s.eligiblePaid
  else if inTime reit s then s.specifiedOnReturn else 0
def attributes (reit : Bool) (s : Spill) :=
  (previousYear reit s,if s.deemedDecemberOnRecordDateRule then 2025 else 2026)

def carryBack : Article "US:855" := ⟨direct validSpill (attributes false)⟩
def reitCarryBack : Article "US:858" := ⟨direct validSpill (attributes true)⟩

def later (day := 15) : Spill :=
  ⟨⟨2026,10,day⟩,⟨2026,10,15⟩,⟨2026,12,15⟩,⟨2026,12,15⟩,50000,50000,false⟩
theorem filing_deadline_distinction :
    attributes false (later 15) = (50000,2026) ∧
    attributes true (later 15) = (0,2026) ∧
    attributes true (later 14) = (50000,2026) := by decide +kernel

structure PassThrough where
  distributionEligible852a : Bool
  foreignSecuritiesClosing : Nat
  closingAssets : Nat
  qualifiedFundOfFunds : Bool
  ownsEligibleCreditBond : Bool
  elected : Bool
  totalPassable : Nat
  shareholderProportionAmount : Nat
  writtenReportMax : Nat
def qualifiesElection (foreign : Bool) (p : PassThrough) :=
  p.distributionEligible852a && p.elected &&
  (if foreign then 2*p.foreignSecuritiesClosing > p.closingAssets || p.qualifiedFundOfFunds
   else p.ownsEligibleCreditBond)
def assigned (p : PassThrough) := min p.totalPassable (min p.shareholderProportionAmount p.writtenReportMax)
def foreignPaid : Article "US:853" :=
  ⟨direct (qualifiesElection true) (fun s =>
    (s.totalPassable,assigned s,"increase dividends-paid deduction; no fund deduction/credit; shareholder adds and deemed paid subject to limits"))⟩
def bondCredit : Article "US:853A" :=
  ⟨direct (qualifiesElection false) (fun s =>
    (s.totalPassable,assigned s,"fund reports interest, no own credit; deemed distribution and limited shareholder credit"))⟩
structure Dividend where
  gainDividend : Bool
  total : Nat
  eligibleReported243 : Nat
  qualifiedReported : Nat
  adjustedGross : Nat
  qualifiedDividendsReceived : Nat
def eligible (d : Dividend) : Nat × Nat :=
  if d.gainDividend then (0,0) else
    (min d.total d.eligibleReported243,if 100*d.qualifiedDividendsReceived < 95*d.adjustedGross
      then min d.total d.qualifiedReported else d.total)
def classification : Article "US:854" :=
  ⟨direct (fun d : Dividend => d.adjustedGross > 0) eligible⟩

theorem capital_is_separate (d : Dividend) (h : d.gainDividend) :
    eligible d = (0,0) := by simp [eligible,h]

structure Determination where
  qualifiedFundDetermination : Bool
  fraudOrWillfulFailureToFile : Bool
  paidEligibleAfter : Nat
  paysBeforeClaim : Bool
  filesAfter : Nat
  increaseOrdinary : Nat
  deductionIncrease : Nat
  deductionDecrease : Nat
  increaseCapital : Nat
  newlyDesignatedCapital : Nat
  ordinaryPaid : Nat
  capitalPaid : Nat
  deriving Repr, ToJson, FromJson

def deductionAvailable (x : Determination) :=
  x.qualifiedFundDetermination && !x.fraudOrWillfulFailureToFile &&
    x.paysBeforeClaim && x.paidEligibleAfter ≤ x.filesAfter &&
    x.paidEligibleAfter ≤ 90 && x.filesAfter ≤ 120
structure DividendCorrection where
  ordinaryLimit : Nat
  capitalLimit : Nat
  ordinaryAllowed : Nat
  capitalAllowed : Nat
  deriving Repr, ToJson, DecidableEq
def adjust (d : Determination) : DividendCorrection :=
  let ord := (d.increaseOrdinary-d.deductionIncrease)+d.deductionDecrease
  let cap := d.increaseCapital-d.newlyDesignatedCapital
  ⟨ord,cap,if deductionAvailable d then min ord d.ordinaryPaid else 0,
    if deductionAvailable d then min cap d.capitalPaid else 0⟩
def deficiency : Article "US:860" := ⟨direct Determination.qualifiedFundDetermination adjust⟩
def deficient (day : Nat) (claim := 120) (bad := false) : Determination :=
  ⟨true,bad,day,true,claim,4500,0,200,3000,1800,5000,2300⟩
theorem separate_windows :
    adjust (deficient 90) = ⟨4700,1200,4700,1200⟩ ∧
    (adjust (deficient 91)).ordinaryAllowed = 0 ∧
    (adjust (deficient 90 121)).capitalAllowed = 0 ∧
    (adjust (deficient 90 119 true)).ordinaryAllowed = 0 := by decide +kernel
end TaxLaw.Funds
