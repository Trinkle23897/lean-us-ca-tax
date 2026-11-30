import TaxLaw.RelatedStockTransfer
import TaxLaw.RepurchasingFamilyShares

namespace TaxLaw.CorporateEarningsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure IntercompanyCashSale where
  deal : RelatedAcquisition
  stateProfits : AcquisitionProfits
  basisUS : Nat
  basisState : Nat
  period : Taxable.Holding
  wages : Nat
  residentSingleLotBothPayersAndBasisVerified : Bool
  deriving Repr, FromJson, ToJson
structure RelatedHolderTaxes where
  us : AcquisitionSplit
  state : AcquisitionSplit
  allocationUS : RepurchaseAllocation
  allocationState : RepurchaseAllocation
  qualified : Nat
  owner : InvestorTaxes
  deriving DecidableEq, Repr, ToJson
def allocation304 (r : AcquisitionSplit) (basis : Nat) : Option RepurchaseAllocation := do
  guard (basis ≤ r.propertyAmount && r.propertyAmount > 0 && r.residual301 == 0)
  let b : OwnerExitBook := ⟨r.propertyAmount,basis,r.buyerDividend+r.issuerDividend⟩
  let s := allocateRepurchase b r.exchange303 (r.exchange302 > 0)
  guard (s.dividend == b.available316 && s.otherExchange == r.exchange302)
  return s
def relatedHolderReturn (p : IntercompanyCashSale) : Option RelatedHolderTaxes := do
  let x := p.deal
  guard (p.residentSingleLotBothPayersAndBasisVerified && !x.foreignBuyer && !x.foreignIssuer &&
    x.issuerShares.holder == .individual && x.issuerShares.on.stamp == p.period.soldOrHeldThrough.stamp &&
    x.price.bank.isNone && x.price.debts.isEmpty && x.price.securities == 0)
  let u ← relatedSplit false x
  let s ← relatedSplit true {x with profits := p.stateProfits}
  let f ← allocation304 u p.basisUS
  let c ← allocation304 s p.basisState
  let (qualified,taxes) ← cashOwnerTaxes p.period p.wages f c
  return ⟨u,s,f,c,qualified,taxes⟩
def relatedHolderRule (k : String) (q : IntercompanyCashSale) : Option (Resolution RelatedHolderTaxes) :=
  if ["US:301","US:302","US:304","US:318","17321"].contains k then
    (relatedHolderReturn q).map fun r => .onlyWhen true r r else none
theorem relatedHolder_cases (k : String) (q : IntercompanyCashSale) (v : RelatedHolderTaxes) :
    resolve (relatedHolderRule k) q = some v ↔ permits (relatedHolderRule k) q v :=
  prescribed_effect _ _ _

-- Variants of Reg. §1.304-2(c), examples 1 and 3. The seller
-- transfers 30 common shares and owns half the buyer. A small
-- unrelated preferred block in the issuer separates voting control
-- from the value test for attribution into that corporation.
def crossSale (half : Nat) : IntercompanyCashSale :=
  let pref : ShareBlock := ⟨3,0,1,false,true,true,[]⟩
  let other := commonBlock 2 half half []
  let before : ShareRegister := ⟨[commonBlock 1 half half [[]],other,pref],true,true⟩
  let after : ShareRegister :=
    ⟨[commonBlock 1 (half-30) (half-30) [[]],other,pref,
      commonBlock 4 30 30 [[.via (.fromCorporation 1 2)]]],true,true⟩
  let issuerOverBuyer : ShareRegister :=
    ⟨[commonBlock 1 50 50 [[.via (.toCorporation half (2*half+1))]],commonBlock 2 50 50 []],true,true⟩
  let parties : PurchaserControl :=
    ⟨{immediate := issuerOverBuyer},{immediate := before},{immediate := simpleOwners 5000 5000},false,true⟩
  let issuerShares : ShareExit :=
    {on := familyExitDate,holder := .individual,before,after,
     propertyRedemptionAndShareClassesVerified := true,essentiallyDifferentAtShareholder := some false}
  let profits : AcquisitionProfits :=
    {buyerEarnings := [⟨30000,false,false,false,false⟩],issuerEarnings := 30000,
     attributionTaxExposureNoDuplicationAndRegulationsSatisfied := true}
  let deal : RelatedAcquisition :=
    {parties,price := {cashAndOtherProperty := 50000},issuerShares,profits,
     buyerAndIssuerAdjustmentsEstablished := true}
  ⟨deal,{profits with buyerEarnings := [⟨40000,false,false,false,false⟩]},
   10000,12500,(Payout.redemptionTest .other).holding,120000,true⟩
def relatedSaleAmounts (x : IntercompanyCashSale) :=
  (relatedHolderReturn x).map fun v =>
    ((v.us.attributedTo,v.us.buyerDividend,v.state.issuerDividend),
     (v.allocationUS.basisForRemainingShares,v.owner.federalAGI,v.owner.californiaAGI))
set_option maxRecDepth 100000 in
theorem indirect_holding_changes_sale :
    relatedSaleAmounts (crossSale 100) = some ((.acquirer,30000,10000),(10000,170000,170000)) ∧
    relatedSaleAmounts (crossSale 50) = some ((.acquirer,0,0),(0,160000,157500)) :=
  by refine ⟨?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
