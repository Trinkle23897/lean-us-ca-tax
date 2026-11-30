import TaxLaw.TargetPurchase
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- Reg. §§1.336-1(b), 1.336-2. Constant outstanding stock,
-- precise basis-point lots and identified group transfers.
-- Include even excluded distributions in the loss fraction.
structure DisposedBlock where
  on : Date
  voteBP : Nat
  valueBP : Nat
  valueOnDispositionDate : Nat
  distributed : Bool := false
  fullyTaxable : Bool := true
  fullStockGain355dOrE : Bool := false
  referenceOrDecedentBasis : Bool := false
  relatedAfterExceptions : Bool := false
  reacquiredBySpecifiedPerson : Bool := false
  deriving Repr, FromJson, ToJson
def qualifiesForDisposition (b : DisposedBlock) :=
  !b.referenceOrDecedentBasis && !b.relatedAfterExceptions && !b.reacquiredBySpecifiedPerson &&
    (b.fullyTaxable || (b.distributed && b.fullStockGain355dOrE))
def dispositionBlock (b : DisposedBlock) : Reorg.Purchased :=
  ⟨b.on,b.voteBP,b.valueBP,qualifiesForDisposition b⟩
inductive Parties336 where
  | sameGroup (consolidatedDue : Date) (statementCopyToTarget : Option Date)
  | separate (sellerDue targetDue : Date)
  | sTarget (targetDue : Date) (everyShareholderJoined : Bool)
  deriving Repr, FromJson, ToJson
def firstDue336 : Parties336 → Date
  | .sameGroup d _ | .sTarget d _ => d
  | .separate seller target => if seller.stamp < target.stamp then seller else target
def papers336 (on : Date) : Parties336 → Bool
  | .sameGroup d copy =>
      copy.any (fun c => c.valid && c.stamp ≤ d.stamp) && d.valid && on.stamp ≤ d.stamp
  | .separate s t => [s,t].all (fun d => d.valid && on.stamp ≤ d.stamp)
  | .sTarget d allJoined => allJoined && d.valid && on.stamp ≤ d.stamp

structure SaleElection336 where
  parties : Parties336
  domesticTargetAndEligibleSeller : Bool
  blocks : List DisposedBlock
  overlap338 : Bool := false
  dispositionFromTargetElection : Bool := false
  writtenAgreementOfRequiredParties : Option Date
  retainedAndStatementsAttachedToTimelyReturns : Bool
  -- Gross amounts realized less respective asset bases. Remove
  -- the stock of lower-tier targets subject to separate elections.
  deemedAssetResults : List Int
  selectedAsset : Nat
  completePeriodsStockStructureAndRegulatedAllocationsChecked : Bool
  deriving Repr, FromJson, ToJson
def scheduled336 (x : SaleElection336) :=
  let lots := x.blocks.map dispositionBlock
  x.completePeriodsStockStructureAndRegulatedAllocationsChecked &&
    x.blocks.all (fun b => b.on.valid && (ISO.afterMonths b.on 12).valid &&
      (!b.fullStockGain355dOrE || b.distributed)) &&
    DRD.validStake (Reorg.interests lots) && x.writtenAgreementOfRequiredParties.all Date.valid
def dispositionDate336 (x : SaleElection336) : Option Date :=
  if scheduled336 x && x.domesticTargetAndEligibleSeller && (!x.overlap338 || x.dispositionFromTargetElection)
    then Reorg.first (x.blocks.map dispositionBlock) else none
structure ElectionAtDisposition where
  day : Date
  windowStart : Date
  agreementDue : Date
  deemedLiquidation : Bool
  distributedValue : Nat
  stockValuePool : Nat
  disallowedTotal : Nat × Nat
  disallowedSelected : Nat × Nat
  deriving Repr, ToJson
def made336 (x : SaleElection336) : Option ElectionAtDisposition := do
  let d ← dispositionDate336 x
  let due := firstDue336 x.parties
  guard (papers336 d x.parties && x.retainedAndStatementsAttachedToTimelyReturns &&
    x.writtenAgreementOfRequiredParties.any (fun a => a.stamp ≤ due.stamp))
  let first := x.blocks.foldl (fun (f : Date) b =>
    if Reorg.inWindow d (dispositionBlock b) && b.on.stamp < f.stamp then b.on else f) d
  let period := x.blocks.filter (fun b => first.stamp ≤ b.on.stamp && b.on.stamp < (ISO.afterMonths first 12).stamp)
  let value := fun pred => ((period.filter pred).map (·.valueOnDispositionDate)).sum
  let distributed := value (·.distributed)
  let allValue := distributed + value (fun b => !b.distributed && qualifiesForDisposition b)
  let loss := (-x.deemedAssetResults.sum).toNat
  let allLoss := (x.deemedAssetResults.map (fun j => (-j).toNat)).sum
  let selected ← x.deemedAssetResults[x.selectedAsset]?
  guard (allValue > 0 || loss == 0)
  let disallowed := (loss*distributed,max 1 allValue)
  let asset := (disallowed.1*(-selected).toNat,disallowed.2*max 1 allLoss)
  return ⟨d,first,due,!period.any (fun b => qualifiesForDisposition b && b.fullStockGain355dOrE),
    distributed,allValue,disallowed,asset⟩

-- Reg. §1.336-2(b)(1)(i)(B)(2), example 1. Unrelated individuals
-- buy 72 shares, and 20 are distributed. Each is worth $60.
def distributedStock336 (joinedOn : Nat) : SaleElection336 :=
  let sale : DisposedBlock :=
    {on := ⟨2025,2,1⟩,voteBP := 7200,valueBP := 7200,valueOnDispositionDate := 4320}
  let distributed := {sale with
    on := ⟨2025,7,1⟩,voteBP := 2000,valueBP := 2000,valueOnDispositionDate := 1200,distributed := true}
  {parties := .separate ⟨2026,4,15⟩ ⟨2025,11,17⟩,domesticTargetAndEligibleSeller := true,
   blocks := [sale,distributed],writtenAgreementOfRequiredParties := some ⟨2025,11,joinedOn⟩,
   retainedAndStatementsAttachedToTimelyReturns := true,deemedAssetResults := [224,-100,-400],
   selectedAsset := 2,completePeriodsStockStructureAndRegulatedAllocationsChecked := true}
def electionLossIs (x : SaleElection336) (total item : Nat) :=
  (made336 x).any (fun r => r.disallowedTotal.1 == total*r.disallowedTotal.2 &&
    r.disallowedSelected.1 == item*r.disallowedSelected.2)
theorem distributed_stock_shares_net_loss :
    let v := distributedStock336 17
    electionLossIs v 60 48 ∧ electionLossIs {v with selectedAsset := 1} 60 12 ∧
    (made336 (distributedStock336 18)).isNone ∧
    (dispositionDate336 {v with overlap338 := true}).isNone ∧
    (dispositionDate336 {v with overlap338 := true,dispositionFromTargetElection := true}).isSome :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
