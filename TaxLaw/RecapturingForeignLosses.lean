import TaxLaw.LookThroughDomesticProfit

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)

-- One target category with nonnegative income, one comparison
-- category with either income or loss, and domestic income or loss.
-- Prior OFLs are in the target category. Positive SLL balances
-- represent amounts owed to the comparison category by the target.
structure ForeignAssetDisposition where
  appreciation : Nat
  alreadyRecognizedForeign : Nat
  amountRecharacterizedInOrdinaryRecapture : Nat
  predominantlyForeignInRelevantPeriod : Bool
  materialFactor : Bool
  domestic381 : Bool
  cfcStock : Bool
  voteOrValueBeforeBP : Nat
  exchangedBasisOr351or721 : Bool
  maintainedPercentage : Bool
  receivedAssets332or368 : Bool
  deriving Repr, ToJson, FromJson
def coveredCFCStock (x : ForeignAssetDisposition) := x.cfcStock && x.voteOrValueBeforeBP > 5000
def preservedHolding (x : ForeignAssetDisposition) :=
  (x.exchangedBasisOr351or721 && x.maintainedPercentage) || x.receivedAssets332or368
def standardForeignAsset (x : ForeignAssetDisposition) :=
  x.predominantlyForeignInRelevantPeriod && x.materialFactor && !x.domestic381
def dispositionExtension (x : ForeignAssetDisposition) (deferred : Bool) :=
  !x.domestic381 && (standardForeignAsset x ||
    (coveredCFCStock x && (!deferred || !preservedHolding x)))

structure LossReallocation where
  otherForeignCategory : Int := 0
  oldSLLFocalOwesOther : Int := 0
  focalOverallForeignLoss : Nat := 0
  foreignPercent : Nat := 50
  priorDomesticAllocatedFocal : Nat := 0
  priorDomesticAllocatedOther : Nat := 0
  domesticBalancesAllPre2018 : Bool := false
  domesticPercent : Nat := 50
  disposed : Option ForeignAssetDisposition := none
  noSpecialCapitalOrGainRecaptureNoOtherLossAccounts : Bool
  deriving Repr, ToJson, FromJson
structure ReallocatedIncome where
  sllOffset : Nat
  newForeignLossOther : Nat
  newDomesticToFocal : Nat
  newDomesticToOther : Nat
  ordinaryOFL : Nat
  oflOnRecognizedGain : Nat
  supplementalGain : Nat
  sllToOther : Int
  remainingSLL : Int
  domesticRecaptureFocal : Nat
  domesticRecaptureOther : Nat
  usNet : Nat
  focalNet : Nat
  otherNet : Nat
  deriving DecidableEq, Repr, ToJson
def applyRecapture (x : LossReallocation) (domestic : Int) (focal : Nat) : Option ReallocatedIncome := do
  guard (x.noSpecialCapitalOrGainRecaptureNoOtherLossAccounts && 50 ≤ x.foreignPercent && x.foreignPercent ≤ 100 &&
    50 ≤ x.domesticPercent && x.domesticPercent ≤ 100 &&
    (x.domesticPercent == 50 || x.domesticBalancesAllPre2018) &&
    domestic+x.otherForeignCategory+focal ≥ 0)
  -- Steps 3 and 4 of Treas. Reg. §1.904(g)-3.
  let otherLoss := (-x.otherForeignCategory).toNat
  let offset := min otherLoss focal
  let oflNew := otherLoss-offset
  let us := domestic.toNat-oflNew
  let a := focal-offset
  let b := x.otherForeignCategory.toNat
  let usLoss := (-domestic).toNat
  let toA := Markets.scaled usLoss a (a+b)
  let toB := usLoss-toA
  let a := a-toA
  let b := b-toB
  -- Recapture against all-category foreign income, limited to
  -- available income in the category with the OFL account.
  let ofl := min x.focalOverallForeignLoss (min a (Markets.scaled (a+b) x.foreignPercent 100))
  guard (x.disposed.all (fun z => z.alreadyRecognizedForeign ≤ min z.appreciation a &&
    z.amountRecharacterizedInOrdinaryRecapture ≤ min ofl z.alreadyRecognizedForeign &&
    z.voteOrValueBeforeBP ≤ 10000))
  let uncovered := (x.disposed.map (fun z => if dispositionExtension z false then
    z.alreadyRecognizedForeign-z.amountRecharacterizedInOrdinaryRecapture else 0)).getD 0
  let extra := min (x.focalOverallForeignLoss-ofl) (min (a-ofl) uncovered)
  let available := a-ofl-extra
  -- Step 6 nets opposite category balances before recharacterization.
  let sll := x.oldSLLFocalOwesOther-offset
  let returned := (min sll.toNat available:Int) - min (-sll).toNat b
  -- Step 7 excludes newly resourced income from the domestic base.
  let oldDomestic := x.priorDomesticAllocatedFocal+x.priorDomesticAllocatedOther
  let od := min oldDomestic (Markets.scaled us x.domesticPercent 100)
  let first := Markets.scaled od x.priorDomesticAllocatedFocal oldDomestic
  let second := od-first
  -- Step 8 recognizes deferred appreciation and recaptures 100%.
  let newGain := (x.disposed.map (fun z => if dispositionExtension z true then
    min (z.appreciation-z.alreadyRecognizedForeign) (x.focalOverallForeignLoss-ofl-extra) else 0)).getD 0
  let left := (available:Int)-returned+first
  let right := (b:Int)+returned+second
  let here := us + ofl + extra + newGain - od
  guard (left ≥ 0 && right ≥ 0 && left+right+here == domestic+x.otherForeignCategory+focal+newGain)
  return ⟨offset,oflNew,toA,toB,ofl,extra,newGain,returned,sll-returned,first,second,here,left.toNat,right.toNat⟩

def lossAccountsExample : LossReallocation :=
  {otherForeignCategory := -10000,oldSLLFocalOwesOther := 18000,focalOverallForeignLoss := 30000,
   priorDomesticAllocatedFocal := 15000,priorDomesticAllocatedOther := 5000,
   noSpecialCapitalOrGainRecaptureNoOtherLossAccounts := true}
def recharacterizedStock (retains : Bool) : LossReallocation :=
  {lossAccountsExample with
   focalOverallForeignLoss := 95000,
   disposed := some ⟨30000,0,0,false,false,false,true,5100,true,retains,false⟩}
theorem ordered_loss_recharacterization :
    (applyRecapture lossAccountsExample 30000 110000).map (fun y =>
      (y.sllOffset,y.sllToOther,y.domesticRecaptureFocal,y.usNet,y.focalNet,y.otherNet)) =
      some (10000,8000,11250,45000,73250,11750) ∧
    (applyRecapture (recharacterizedStock true) 30000 110000).map (·.supplementalGain) = some 0 ∧
    (applyRecapture (recharacterizedStock false) 30000 110000).map (·.supplementalGain) = some 30000 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
