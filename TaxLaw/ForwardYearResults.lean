import TaxLaw.SyntheticOwnership

namespace TaxLaw.BusinessCreditsLaw
open Lean Markets
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure ForwardPosting where
  income : Entry
  charge : Nat := 0
  basisAfterSale : Option Nat := none
  deliveryAdjustment : Nat := 0
  deriving DecidableEq, Repr, ToJson

def forwardPosting : SyntheticTransactions → Option ForwardPosting
  | .returnForTime x => do
    guard (Markets.applies1258 x.transaction)
    return {income := ← conversionPosting x}
  | .lockedGain x => do
    let s ← substitutedSale x
    return {income := s.income,basisAfterSale := some s.newCost}
  | .longExposure x => do
    let d ← syntheticallyOwned x
    guard (!x.specialUnderlyingRate || d.currentUnderlyingRateLong == 0)
    return {income := syntheticPosting d,charge := d.additionalInterestOutsideAMT,
            deliveryAdjustment := d.alreadyAccountedOnDelivery}

inductive ForwardFiling where
  | singleProtected (original : ProtectedLot)
  | fixedReturn (original : Convert)
  | extended (before : Personal.Input) (books : Four SyntheticTransactions)
      (passive2025StateTreatmentInterestDeductibilityAndAllOtherEventsReconciled : Bool)
  deriving Repr, ToJson, FromJson

structure ForwardResults where
  events : Four ForwardPosting
  incomeTaxes : TaxedPositions
  federalWithCharge : Int
  californiaWithCharge : Int
  deriving Repr, DecidableEq, ToJson

def chargeSeparately (p : Four ForwardPosting) (income : TaxedPositions) : ForwardResults :=
  ⟨p,income,income.usNet+p.federal.charge,income.caNet+p.california.charge⟩

def fileForwards : ForwardFiling → Option ForwardResults
  | .singleProtected x => do
    let v ← (hedged x).toOption
    let p := v.sets.map (fun s => ForwardPosting.mk s.income 0 (some s.newCost) 0)
    return chargeSeparately p (positionReturn (p.map (·.income)) v.owner)
  | .fixedReturn x => do
    let v ← (timeSale x).toOption
    let p := ForwardPosting.mk v.treated 0 none 0
    return chargeSeparately (dual p p) (positionReturn (dual v.treated v.treated) v.owner)
  | .extended x books ok => do
    guard ok
    let p ← priceFour books forwardPosting
    return chargeSeparately p (← passivePositions x (p.map (·.income)))

def forwardIncomeRule (k : String) (q : ForwardFiling) : Option (Resolution ForwardResults) := do
  guard (["US:1258","US:1259","US:1260"].contains k)
  let v ← fileForwards q
  return .onlyWhen true v v

theorem forwardIncome_exact (k : String) (q : ForwardFiling) (v : ForwardResults) :
    resolve (forwardIncomeRule k) q = some v ↔ permits (forwardIncomeRule k) q v :=
  prescribed_effect _ _ _

def syntheticCharge (charged : Bool) : ForwardFiling :=
  let us := longIndex false
  let assessed := if charged then {us with priorInterest := [underpaymentForOwnership]} else us
  .extended (Markets.pay 204000) (dual (.longExposure assessed) (.longExposure us)) true

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

theorem charge_outside_credit_and_amt_bases :
    let exempted := (fileForwards (syntheticCharge false)).map (·.federalWithCharge)
    exempted.isSome ∧ (fileForwards (syntheticCharge true)).map (·.federalWithCharge) =
      exempted.map (·+144) := by decide +kernel

theorem constructive_year_respects_minimum_tax_basis :
    (fileForwards (.singleProtected (Markets.lockShares 31))).map
      (fun v => (v.events.map (fun r => r.income.capital.long))) = some ⟨190000,90000,180000,90000⟩ :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
