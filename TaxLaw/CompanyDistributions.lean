import TaxLaw.DividendsReturn
import TaxLaw.Dividends

namespace TaxLaw.Payout
open Lean SourceReading

inductive Property where
  | ownStockOrRights | usual (repurchaseOwnShares : Bool)

def meaning : Property → Bool × Bool
  | .ownStockOrRights => (false,false)
  | .usual exchange => (true,exchange)

def what : Article "US:317" := ⟨direct (fun _ => true) meaning⟩

structure Assets where
  cash : Nat
  distributedFMV : Nat
  assetBasis : Nat
  corporateNoteFMV : Nat
  ownPrincipalOrOIDPrice : Nat
  liabilityOnOtherProperty : Nat
  otherLiabilityAssumed : Nat
  deriving Repr, ToJson, FromJson

def amount (p : Assets) :=
  p.cash+p.distributedFMV+p.corporateNoteFMV-p.liabilityOnOtherProperty-p.otherLiabilityAssumed

/-- Both §336(b) liabilities allocable to the single asset.
    Own obligations and own stock handled separately. -/
def price (p : Assets) := max p.distributedFMV (p.liabilityOnOtherProperty + p.otherLiabilityAssumed)
def corporateGain (p : Assets) := price p-p.assetBasis
def depreciated : Article "US:311" := ⟨direct (fun _ => true) corporateGain⟩

theorem no_distributed_loss (x : Assets) (fmv : x.distributedFMV < x.assetBasis)
    (l : x.liabilityOnOtherProperty+x.otherLiabilityAssumed ≤ x.assetBasis) :
    corporateGain x = 0 := by unfold corporateGain price; omega

structure Shareholder where
  dividend : Nat
  basisRecovered : Nat
  remainingBasis : Nat
  taxableGain : Nat
  before1913Excluded : Nat
  receivedAssetBasis : Nat
  receivedNoteBasis : Nat
  deriving Repr, ToJson, DecidableEq

def distribution (p : Assets) (stockBasis dividendCeiling legacyAppreciation : Nat) : Shareholder :=
  let v := amount p
  let d := min v dividendCeiling
  let cost := min stockBasis (v-d)
  let rest := v-d-cost
  ⟨d,cost,stockBasis-cost,rest-legacyAppreciation,min legacyAppreciation rest,
    p.distributedFMV,p.corporateNoteFMV⟩

theorem exhausted (p : Assets) (basis ep legacy : Nat) :
    let s := distribution p basis ep legacy
    s.dividend+s.basisRecovered+s.taxableGain+s.before1913Excluded = amount p ∧
    s.basisRecovered+s.remainingBasis = basis ∧ (s.taxableGain > 0 → s.remainingBasis = 0) := by
  simp only [distribution]; omega

def epSpecial (owner : DRD.Stake) (eligible : Bool) :=
  eligible && (owner.voteBP ≥ 2000 || owner.valueBP ≥ 2000)

def dividends : Article "US:301" := ⟨direct (fun _ => true)
  (fun i : Assets × Nat × Nat × Nat × DRD.Stake × Bool =>
    (distribution i.1 i.2.1 i.2.2.1 i.2.2.2.1,epSpecial i.2.2.2.2.1 i.2.2.2.2.2))⟩
/-- For 2025 no deduction is available under §24402. -/
def localThreshold : Article "CA:24452" := ⟨direct DRD.validStake (fun s => epSpecial s false)⟩

theorem ownership_tests :
    epSpecial ⟨2000,1999⟩ true = true ∧ DRD.basicRate ⟨2000,1999⟩ = 50 := by decide +kernel

/-- Single distribution at the end of the year. Current E&P is
    available even when beginning accumulated E&P was negative. -/
def pool (beginning current : Int) :=
  current.toNat + (beginning+min 0 current).toNat

def dividendTest : Article "US:316" := ⟨direct (fun _ => true)
  (fun x : Nat × Int × Int => min x.1 (pool x.2.1 x.2.2))⟩

theorem old_deficit (opening now : Int) (deficit : opening < 0) :
    pool opening now = now.toNat := by unfold pool; omega

structure Earnings where
  appreciation : Nat
  current : Int
  available : Nat
  reduction : Nat
  nextYear : Int
  deriving Repr, ToJson, DecidableEq

/-- Asset basis supplied for earnings purposes. Use where debt
    does not exceed fair value and §312 special adjustments have
    been made, including the taxes on the recognized gain. -/
def adjust (p : Assets) (accumulated beforeGain : Int) : Earnings :=
  let gain := p.distributedFMV-p.assetBasis
  let now := beforeGain+gain
  let maxAvailable := pool accumulated now
  let paid := p.cash+p.ownPrincipalOrOIDPrice+max p.assetBasis p.distributedFMV-
              p.liabilityOnOtherProperty-p.otherLiabilityAssumed
  let used := min maxAvailable paid
  ⟨gain,now,maxAvailable,used,accumulated+now-used⟩

def retained : Article "US:312" :=
  ⟨direct (fun i : Assets × Int × Int =>
    i.1.liabilityOnOtherProperty+i.1.otherLiabilityAssumed ≤ i.1.distributedFMV)
    (fun i => adjust i.1 i.2.1 i.2.2)⟩

theorem available_cap (p : Assets) (opening current : Int) :
    (adjust p opening current).reduction ≤ (adjust p opening current).available := by
  unfold adjust; dsimp only; exact Nat.min_le_left _ _

end TaxLaw.Payout
