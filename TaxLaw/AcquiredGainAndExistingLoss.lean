import TaxLaw.OtherAttributesRestricted
import TaxLaw.SuccessorOperatingReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

-- Carryover basis under §362(b). Gain-only sales in 2025, with no
-- intervening basis changes, liquidation, or separate §382 ceiling.
structure TargetAsset where
  atTransfer : Nat
  federalBasis : Nat
  stateBasis : Nat
  sale : Option (California.Date × Nat) := none
  deriving Repr, ToJson, FromJson
def provedTargetAsset (day : California.Date) (a : TargetAsset) :=
  a.sale.all (fun (sold,price) => sold.valid2025 && day.stamp ≤ sold.stamp &&
    max a.stateBasis a.federalBasis ≤ price)
def acquiredAppreciation (lots : List TargetAsset) (state : Bool) : Recognitions :=
  let basis := fun x => if state then TargetAsset.stateBasis x else x.federalBasis
  let position := lots.map fun a => BeforeChangeAsset.mk .included a.atTransfer (basis a)
  let sales := lots.filterMap fun a => a.sale.map fun (day,price) =>
    RecognizedAsset.mk .gain day (price-basis a) (some true) (some (a.atTransfer,basis a)) 0
  {position := {assets := position},events := sales,methodAndNonrecognitionAdjustmentsVerified := true}
def saleIncome384 (r : Recognitions) := (r.events.map (·.amount)).sum

structure AbsorbedCompany where
  acquisition : AcquisitionPair
  buyerBeforeSales : Corp.Corporation2025
  lots : List TargetAsset
  buyerLossYear : Nat
  federalLoss : Nat
  stateLoss : Nat
  stateAMTLoss : Nat
  -- Domestic statutory asset transfer. All required gain-issuer
  -- assets, evidence, credits, same AMT basis and limits verified.
  soleBuyerLossUnchangedBasisAndScopeConfirmed : Bool
  deriving Repr, ToJson, FromJson
structure BuyerOffset where
  realized : Nat
  protectedAmount : Nat
  usableLoss : Nat
  deriving Repr, ToJson, DecidableEq
structure CrossedReturn where
  federal : BuyerOffset
  state : BuyerOffset
  stateAMTUsed : Nat
  taxes : CompanyTaxes
  deriving Repr, ToJson, DecidableEq
def ceiling384 (pair : AcquisitionPair) (r : Recognitions) (n loss : Nat) :=
  capacity384 {involved := pair, year := EnterpriseLaw.calendar25, recognition := r,totalIncome := n,earlierCarry := loss}
def buyerSaleReturns (x : AbsorbedCompany) : Option CrossedReturn := do
  let a := x.acquisition
  let .assets t := a.path | none
  guard (x.soleBuyerLossUnchangedBasisAndScopeConfirmed && a.day.valid2025 &&
    (acquisition384 a.path == some true) && singleLossBase x.buyerBeforeSales &&
    2008 ≤ x.buyerLossYear && x.buyerLossYear < 2025 &&
    x.lots.all (provedTargetAsset a.day) && (x.lots.map (·.atTransfer)).sum == t.price.targetProperties)
  let u := acquiredAppreciation x.lots false
  let v := acquiredAppreciation x.lots true
  let f := Payout.gainCompany x.buyerBeforeSales (saleIncome384 u) (saleIncome384 v)
  let gross ← (Corp.calculate f).toOption
  guard (!gross.protectedTrade && gross.classification != .exempt)
  let stateBase := gross.caBeforeLoss.toNat
  let stateRoom ← ceiling384 a v stateBase x.stateLoss
  let stateLimit := if gross.caNOLSuspended then 0 else stateRoom
  let state := min stateLimit x.stateLoss
  let alt := min stateLimit (min x.stateAMTLoss ((9*stateBase+5)/10))
  let afterState := {f with state := {f.state with ordinaryNOL := state,eligibleAMTNOL := alt}}
  let interim ← (Corp.calculate afterState).toOption
  let federalBase := interim.federal.beforeLoss.toNat
  let federalRoom ← ceiling384 a u federalBase x.federalLoss
  let used := min x.federalLoss federalRoom
  let taxes ← (Corp.calculate {afterState with us := {afterState.us with losses := [⟨x.buyerLossYear,used⟩]}}).toOption
  guard (taxes.california.taxable.toNat+state == stateBase && taxes.california.amti.toNat+alt == stateBase)
  return ⟨⟨saleIncome384 u,federalBase-federalRoom,taxes.federal.loss.old+taxes.federal.loss.recent⟩,
    ⟨saleIncome384 v,stateBase-stateRoom,state⟩,alt,companyTaxLines taxes⟩

def protectedSalesRule (k : String) (x : AbsorbedCompany) : Option (Resolution CrossedReturn) :=
  if ["US:384","US:368","24451"].contains k then
    (buyerSaleReturns x).map fun r => .onlyWhen true r r else none
theorem protectedSales_cases (k : String) (q : AbsorbedCompany) (v : CrossedReturn) :
    resolve (protectedSalesRule k) q = some v ↔ permits (protectedSalesRule k) q v :=
  prescribed_effect _ _ _

def saleByBuyer (vote : Nat) : AbsorbedCompany :=
  ⟨boughtPair vote,Cases.company,[⟨500000,400000,460000,some (⟨2025,9,1⟩,550000)⟩,
     ⟨500000,350000,310000,none⟩],2017,300000,300000,300000,true⟩
def gapOnResale (vote : Nat) :=
  (buyerSaleReturns (saleByBuyer vote)).map (fun r =>
    (r.federal.protectedAmount,r.state.protectedAmount,r.taxes.federalTax,r.taxes.californiaTax))
theorem different_protected_gains :
    gapOnResale 50 = some (100000,40000,21000,3536) ∧ gapOnResale 51 = some (0,0,0,800) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
