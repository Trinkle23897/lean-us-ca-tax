import TaxLaw.MortgageEntities
import TaxLaw.DistributionReturn

namespace TaxLaw.Funds
open Lean SourceReading

structure Regular where
  accrued : Nat
  yield110AFRSinceAcquisition : Nat
  incomeActuallyIncludibleSinceAcquisition : Nat
  dispositionGain : Nat
  deriving Repr, FromJson, ToJson
def converted (s : Regular) :=
  min s.dispositionGain (s.yield110AFRSinceAcquisition-s.incomeActuallyIncludibleSinceAcquisition)
def ordinaryAccrued (r : Regular) := r.accrued+converted r
def onSale (r : Regular) := (ordinaryAccrued r,r.dispositionGain-converted r)
def actualDebt : Article "US:860B" := ⟨direct (fun _ => true) onSale⟩

structure Stake where
  openingBasis : Nat
  quarterNet : Int
  days : Nat
  sumDailyOwnershipBP : Nat
  closingDistribution : Nat
  statutoryDailyAccrualsHeld : Nat
  disregardAccruals : Bool
  deriving Repr, FromJson, ToJson
structure Residual where
  allocated : Int
  distributionGain : Nat
  allowedLoss : Nat
  carriedLoss : Nat
  endingBasis : Nat
  excessInclusion : Nat
  deriving Repr, ToJson, DecidableEq

def usableStake (r : Stake) :=
  90 ≤ r.days && r.days ≤ 92 && r.sumDailyOwnershipBP ≤ 10000*r.days
def allocation (p : Stake) : Int :=
  let a := DRD.ratio p.sumDailyOwnershipBP (10000*p.days) p.quarterNet.natAbs
  if p.quarterNet < 0 then -(a:Int) else a
def computeShare (p : Stake) : Residual :=
  let share := allocation p
  let grossBasis := share.toNat+p.openingBasis
  let after := grossBasis-p.closingDistribution
  let loss := (-share).toNat
  ⟨share,p.closingDistribution-grossBasis,min loss after,loss-after,after-loss,
    share.toNat-(if p.disregardAccruals then 0 else p.statutoryDailyAccrualsHeld)⟩

def residualAllocation : Article "US:860C" := ⟨direct usableStake computeShare⟩
def floorInclusions (allowed excess : Nat) := max allowed excess
def ordinaryFloor : Article "US:860E" :=
  ⟨direct (fun _ => true) (fun x : Nat × Nat × Nat =>
    (floorInclusions x.1 x.2.2,floorInclusions x.2.1 x.2.2,"excess is UBTI; exclude from NOL calculations"))⟩
inductive Amendment where
  | conformingCAREScrossReference | inflationActAMTreference | remainder
  deriving DecidableEq
def olderReferences : Article "CA:24876" :=
  ⟨direct (fun a : Amendment => a != .remainder) (fun _ => "do not apply the specified federal amendment")⟩

theorem interest_and_gain (p : Regular) :
    (onSale p).1 + (onSale p).2 = p.accrued+p.dispositionGain := by
  simp only [onSale,ordinaryAccrued,converted]; omega

theorem loss_and_basis (p : Stake) :
    let q := computeShare p
    q.allowedLoss+q.carriedLoss = (-q.allocated).toNat ∧
    q.endingBasis+q.allowedLoss+p.closingDistribution =
      q.allocated.toNat + p.openingBasis + q.distributionGain ∧
    q.excessInclusion ≤ q.allocated.toNat := by
  simp only [computeShare]; omega

inductive Security where
  | regular (x : Regular)
  | residual (x : Stake)
  deriving Repr, ToJson, FromJson
structure Holder where
  wages : Nat
  longTerm : Bool
  instrument : Security
  approvedAccountBasisAndTimingNoOtherActivity : Bool
  deriving Repr, ToJson, FromJson
structure Investor where
  ordinary : Int
  gain : Nat
  residual : Option Residual
  owner : Personal.Output
  deriving Repr, ToJson

def investment (q : Holder) : Except String Investor := do
  let (income,gain,residual) ← match q.instrument with
    | .regular p =>
      if p.accrued > p.incomeActuallyIncludibleSinceAcquisition then throw "Inconsistent accrual"
      else pure ((ordinaryAccrued p : Int),p.dispositionGain-converted p,none)
    | .residual p => do
      if !usableStake p then throw "Invalid quarter or weighted daily ownership"
      let v := computeShare p
      pure ((v.allocated.toNat : Int)-v.allowedLoss,v.distributionGain,some v)
  if !q.approvedAccountBasisAndTimingNoOtherActivity || q.wages < 60000 ||
      (q.wages:Int)+income < 60000 || q.wages+income.toNat+gain > 150000 then
    throw "Single US/CA resident, ordinary wages, one security, one quarter of residual activity, no loss limits, other basis adjustments, minimum tax or binding §860E floor."
  let owner := Payout.ordinaryOwner q.wages q.longTerm gain 0
  let h := {owner.base.household with otherIncome := income}
  let x ← Personal.calculate {owner with base := {owner.base with household := h}}
  return ⟨income,gain,residual,x⟩

def security (income : Int) : Holder :=
  ⟨100000,true,.residual ⟨7000,income,90,180000,5000,400,false⟩,true⟩
def noteIncome (benchmark : Nat) : Holder :=
  ⟨100000,true,.regular ⟨4000,benchmark,8000,5000⟩,true⟩
theorem capped_basis :
    computeShare ⟨7000,-20000,90,180000,5000,400,false⟩ = ⟨-4000,0,2000,2000,0,0⟩ ∧
    computeShare ⟨7000,20000,90,180000,5000,400,false⟩ = ⟨4000,0,0,0,6000,3600⟩ :=
    by decide +kernel
end TaxLaw.Funds
