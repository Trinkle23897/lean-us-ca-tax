import TaxLaw.DomesticExports
namespace TaxLaw.Overseas
open Lean SourceReading Markets

-- Full ownership, nonnegative EP; segregate the special deemed
-- distribution from producer-loan foreign investments before entry.
structure DiscIncome where
  loansInterest : Nat
  prescribedCarryGains : Nat
  militaryIncome : Nat
  allocatedAboveTenMillion : Nat
  taxableBeforeDistributions : Nat
  boycott : Fraction
  coveredBribes : Nat
  cCorp : Bool
  currentEP : Nat
  deriving Repr, ToJson, FromJson
def deemedExport (x : DiscIncome) :=
  let v := x.loansInterest+x.prescribedCarryGains+DRD.ratio 1 2 x.militaryIncome+x.allocatedAboveTenMillion
  let tail := x.taxableBeforeDistributions-v
  let added := DRD.ratio
        ((if x.cCorp then x.boycott.total else 0) + 16*x.boycott.owned) (17*x.boycott.total) tail
  min x.currentEP (v+added+x.coveredBribes)
def installmentsOnExit (previousRun : Nat) := min 10 (2*previousRun)
def deferralInterestCents (chapterWith chapterWithout : Nat) :=
  DRD.ratio 41641381 1000000000 ((chapterWith-chapterWithout)*100)
def deemedExportIncome : Article "US:995" :=
  ⟨direct (fun a : DiscIncome × Nat × Nat => a.1.boycott.valid) (fun (x,a,b) =>
    (deemedExport x,deferralInterestCents a b))⟩

-- Pools are, in order, PT income, accumulated DISC income, other EP.
-- In cure use rotated order. §996(a)(2) C-corp receipt cure split
-- requires two different orderings and is outside this worksheet.
def rotate (p : Pools) : Pools := ⟨p.second,p.normal,p.first⟩
def afterPayment (p : Pools) (cash : Nat) (special : Bool) :=
  if special then rotate (rotate (leftAfter (rotate p) cash)) else leftAfter p cash
def paidFromExport : Article "US:996" :=
  ⟨direct (fun q : Pools × Nat × Bool × Nat => q.2.1 ≤ q.1.total)
    (fun (p,cash,sp,b) =>
       let q := afterPayment p cash sp
       let excl := p.first-q.first
       (q,cash-excl,lastBasis b 0 excl none))⟩
def receivedProperty : Article "US:997" :=
  ⟨direct (fun q : Bool × Bool × Nat => q.1 && q.2.1)
    (fun (_,_,individualDistributionAmount) => (individualDistributionAmount,individualDistributionAmount))⟩
theorem paid_pool (p : Pools) (a : Nat) (b : Bool) (h : a ≤ p.total) :
    (afterPayment p a b).total + a = p.total ∧ p.first-(afterPayment p a b).first ≤ a := by
  cases b <;> simp [afterPayment,leftAfter,rotate,Pools.total] at * <;> omega
theorem deemed_limited (d : DiscIncome) (run : Nat) :
    deemedExport d ≤ d.currentEP ∧ installmentsOnExit run ≤ 10 ∧
     installmentsOnExit run ≤ 2*run := by
  exact ⟨Nat.min_le_left _ _,Nat.min_le_left _ _,Nat.min_le_right _ _⟩

structure ExportInterest where
  validOwnershipAndNoSeparateLoansOrCureSplits : Bool
  current : DiscIncome
  openingAfterPrimaryAllocation : Pools
  shareCost : Nat
  cash : Nat
  assetCure : Bool
  chapterIfIncluded : Nat
  chapterActual : Nat
  deriving Repr, ToJson, FromJson
structure OwnerDISC where
  inclusion : Nat
  paidExempt : Nat
  paidIncome : Nat
  excessGain : Nat
  interestCents : Nat
  basis : Nat
  balances : Pools
  deriving DecidableEq, Repr, ToJson
def shareholderDISC (x : ExportInterest) : Except String OwnerDISC := do
  let deemed := deemedExport x.current
  let s := x.openingAfterPrimaryAllocation
  if !x.validOwnershipAndNoSeparateLoansOrCureSplits || !x.current.boycott.valid ||
    s.second < deemed || x.cash > s.total then
    throw "Single 365-day shareholder of qualified DISC; pre-allocated DISC EP before deemed dividend; verify Form 8404 worksheet inputs and separate special cure period. No deficits or producer-loan investments."
  let p := {s with first := s.first+deemed, second := s.second-deemed}
  let q := afterPayment p x.cash x.assetCure
  let free := p.first - q.first
  let cost := lastBasis x.shareCost deemed free none
  return ⟨deemed,free,x.cash-free,cost.2,deferralInterestCents x.chapterIfIncluded x.chapterActual,cost.1,q⟩
def loanIncome (special := false) (company := false) : ExportInterest :=
  ⟨true,⟨1000,0,0,0,35000,⟨0,1⟩,0,company,35000⟩,⟨6000,39000,2000⟩,3000,7500,special,5900,5500⟩
end TaxLaw.Overseas
