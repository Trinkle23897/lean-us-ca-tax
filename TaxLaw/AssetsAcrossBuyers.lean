import TaxLaw.PurchasedReplacement
import TaxLaw.AssetPurchaseValue

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Disposition
open CorporateEarningsLaw (TargetProperties TargetAssetClass AssetOnPurchase residualValue capacityByClass)

namespace SaleInstances
deriving instance Repr, ToJson, FromJson for Ground, Disposition.Loan, Customs, Disposition.Allocation
end SaleInstances

def rent1055 (x : Ground) : List EstimateLine :=
  let ok := asMortgage x
  let t := metTest
  [t ok,taxLine ok "Treat redeemable rent as a mortgage.",taxLine ok "Real property subject to mortgage.",
   t (x.taxYearEnds>19630410),t ok,
   baseLine (ok && x.createdByHolderAtTransferBeforeOrOn04101963) (x.considered.getD x.priorBasis),
   t ok,t (x.assignableWithoutConsent && x.termWithOptionsExceeds15),
   t x.statutoryRightToRedeemWholeAtDeterminablePrice,t x.primarilySecurity,numbers ok 163]

def exchangeLoan (x : Disposition.Loan) :=
  [baseLine (lends x) 0,metTest (lends x),metTest x.identicalReturn,metTest x.substituteAllDistributions,
   metTest (!x.riskOrOpportunityReduced),metTest x.meetsFurtherRegulations,baseLine (lends x) x.basis]

def customsCost (x : Customs) :=
  let ok := x.entryForConsumptionOrRegulatoryImport && x.related482
  [baseLine ok (costAllowed x),baseLine ok x.costsInBoth,baseLine ok x.correspondingCustomsAmount,
   baseLine ok (x.costsInBoth-x.correspondingCustomsAmount),metTest ok,
   baseLine ok x.correspondingCustomsAmount,metTest x.entryForConsumptionOrRegulatoryImport]

def vesselDirection (obsolete : Bool) :=
  [taxLine obsolete "Apply 46 USC §57307.",taxLine (!obsolete) "Apply title 46, chapter 533."]

structure Acquisition1060 where
  facts : Disposition.Allocation
  assets : TargetProperties
  buyerConsideration : Nat
  sellerConsideration : Nat
  writtenAmountForSelected : Option Nat := none
  exchangePart1031 : Bool := false
  subsequentChange : Bool := false
  relatedPersonEntersAgreement : Bool := false
  deriving Repr, ToJson, FromJson

namespace Acquisition1060
def asset (x : Acquisition1060) := x.assets.selected.bind fun i => x.assets.property[i]?
def intangible (x : Acquisition1060) := x.asset.all (fun p => p.kind== .intangible197)
def amount (x : Acquisition1060) (seller : Bool) : Option Rat := do
  let v := x.assets
  let rules := allocationRules x.facts
  let price := if seller then x.sellerConsideration else x.buyerConsideration
  guard (rules.1 && (!rules.2.1 || (x.intangible && x.facts.section755Applies)) &&
    v.selected.all (fun i => i<v.property.length))
  if rules.2.2.1 then
    if let some n := x.writtenAmountForSelected then
      guard (n≤price)
      return (n : Rat)
  guard (v.allClassesValuesAndNoSpecialAllocationOrLossRestrictions && price≥capacityByClass v seller 1)
  return residualValue v seller price x.asset

def delta (x : Acquisition1060) :=
  let basis := (x.asset.map (·.sellerBasis)).getD x.assets.goodwillBasis
  (x.amount true).map fun n => n-(basis:Rat)

def lines (x : Acquisition1060) : List EstimateLine :=
  let a := x.facts
  let c := allocationRules a
  let info := c.2.2.2.1
  let owner := c.2.2.2.2
  let v := x.amount false
  let n := v.getD 0
  let t := metTest
  let value := fun k => fractionLine (k && v.isSome) n.num.toNat n.den
  [t c.1,value (!c.2.1),taxLine (!c.2.1 && x.delta.isSome) ("Seller gain or loss $" ++ toString (x.delta.getD 0)),
   value c.1 ++ taxLine c.2.2.1 "Written agreement binds both parties.",
   t info,value (info && x.intangible),t (info && x.subsequentChange),t info,
   t c.1,t a.transferBusinessCostBasisIgnoring1031Portion,t a.transferBusinessCostBasisIgnoring1031Portion,
   t (c.1 && x.exchangePart1031),t c.2.1,value (c.2.1 && x.intangible),t (c.2.1 && info),
   t owner,t (a.section318AttributedImmediatelyBeforePPM≥100000),t a.equityTransferWithOwnerOrRelatedAgreement,
   taxLine owner "Furnish agreement and ownership information.",t owner,rateAtRow true a.section318AttributedImmediatelyBeforePPM 1000000,
   t owner,t x.relatedPersonEntersAgreement,numbers (owner || info) 6721]
end Acquisition1060

def lease1055 : Ground := ⟨20251231,true,true,true,true,true,some 21000,11000⟩
def returnedStock : Disposition.Loan := ⟨true,true,true,false,true,40000⟩
def importsCost : Customs := ⟨true,true,98000,80000,1200⟩
def purchasedTrade (rejected : Bool) : Acquisition1060 :=
  let a : TargetProperties := ⟨[⟨.cash,9000,0,9000⟩,⟨.inventory,31000,0,25000⟩],2000,none,true⟩
  { facts:=⟨true,false,false,true,rejected,100000,true⟩,assets:=a,
    buyerConsideration:=75000,sellerConsideration:=72000,writtenAmountForSelected:=some 30000 }

theorem stipulated_goodwill_or_residual_method :
    (purchasedTrade false).amount false=some 30000 ∧ (purchasedTrade true).amount false=some 35000 ∧
    (purchasedTrade true).delta=some 30000 ∧ costAllowed importsCost=81200 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
