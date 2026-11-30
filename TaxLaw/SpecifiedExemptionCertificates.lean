import TaxLaw.RetailMediaRelief
import TaxLaw.LactationSales

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw SaleExemptionsLaw
open California (Date)
def section6009Use (q : GoodsLaw.Access) :=
  if q.date.year ≥ 2027 then GoodsLaw.afterExpansion .exercise q == some true
  else q.date.valid && GoodsLaw.tangible q.physical.property &&
    q.ordinaryOwnerOrLesseeRightOrLesseePossession && !q.actualSaleInRegularBusiness
structure PurposeCertificate where
  writtenClaimForChapterExemptPurpose : Bool
  sellerGoodFaith : Bool
  differentPurpose : Bool
  activity : GoodsLaw.Access
  cost : Nat
  deriving Repr, ToJson, FromJson
def deemedSaleAtCost (liable : Bool) (d : Date) (cost : Nat) :=
  regionalRow liable "Purchaser owes sales tax on deemed retail sale at other use. Gross receipts equal cost." ++
    startsOn liable d ++ regionalAmount liable cost
def differentUseRows (src : String) (p : PurposeCertificate) : Plan RegionalEffect :=
  let c := p.writtenClaimForChapterExemptPurpose
  let used := section6009Use p.activity
  ⟨src,[regionalRow (c && p.sellerGoodFaith) "Certificate relieves seller." ++
      deemedSaleAtCost (c && p.differentPurpose && used) p.activity.date p.cost,
    retailCriterion used ++ regionalRow true "Apply §6009 without the §6009.1 exclusion."]⟩

structure FuelRefundClaim where
  certified6011or6012 : Bool
  prescribedForm : Bool
  sellerGoodFaith : Bool
  useQualifies : Bool
  obtainedRefundOrCredit : Bool
  federalExcisePaid : Nat
  applicableRatePPM : Nat
  taxRemittedBySeller : Nat
  knewAtPurchase : Bool
  personalGainOrEvadingTax : Bool
  purposeToEvadeTaxPaymentToSeller : Bool
  deriving Repr, ToJson, FromJson
def taxOnCertifiedFuel (p : FuelRefundClaim) := (p.federalExcisePaid : Rat)*p.applicableRatePPM/1000000
def fraudulentFuelClaim (p : FuelRefundClaim) := p.certified6011or6012 && p.knewAtPurchase
def fuelFalsePenalty (p : FuelRefundClaim) :=
  if fraudulentFuelClaim p && (p.personalGainOrEvadingTax || p.purposeToEvadeTaxPaymentToSeller)
  then max 50000 (taxOnCertifiedFuel p/10) else 0
def fuelExciseClaimRows (src : String) (p : FuelRefundClaim) : Plan RegionalEffect :=
  let c := p.certified6011or6012 && p.prescribedForm
  let back := c && (!p.useQualifies || !p.obtainedRefundOrCredit)
  let fraud := fraudulentFuelClaim p
  let tax := taxOnCertifiedFuel p
  ⟨src,[regionalRow p.certified6011or6012 "Use prescribed form." ++ retailCriterion c,
    regionalRow (c && p.sellerGoodFaith) "Certificate relieves seller." ++
      regionalRow back "Purchaser liability measured on federal excise, net of seller remittance." ++
      measured back (max 0 (tax-p.taxRemittedBySeller)),
    regionalRow fraud "Knowing certifier, including officer or employee, liable for tax absent certification. Tax and additional penalty follow. Interest and other penalties may apply." ++
      measured fraud tax ++ measured fraud (fuelFalsePenalty p),
    regionalRow (fraud && p.purposeToEvadeTaxPaymentToSeller) "Section 7153 misdemeanor."]⟩

structure MilitaryConstruction where
  inCalifornia : Bool
  careOrTemporaryPatientFamilyResidenceOnUSBase : Bool
  vaCenterOrTemporaryResidenceOfPatientFamilies : Bool
  nonprofit501c3 : Bool
  builtAsDefense2601OrVAGift8301 : Bool
  buyerIsNonprofit : Bool
  buyerContractedToBuildForNonprofit : Bool
  necessaryToBuildOrEquip : Bool
  incorporated : Bool
  transferredAsPartOfGift : Bool
  purchasedForBuyersUseInProject : Bool
  offerAccepted : Date
  facilityAccepted : Date
  bought : Date
  retailerSubjectToCollection : Bool
  buyerProvidedPrescribedCertificate : Bool
  sellerRetainedAndProducedOnRequest : Bool
  differentUse : Option Date
  cost : Nat
  deriving Repr, ToJson, FromJson
def militaryLocation (x : MilitaryConstruction) :=
  x.inCalifornia && (x.careOrTemporaryPatientFamilyResidenceOnUSBase || x.vaCenterOrTemporaryResidenceOfPatientFamilies)
def militaryNonprofit (x : MilitaryConstruction) :=
  militaryLocation x && x.nonprofit501c3 && x.builtAsDefense2601OrVAGift8301
def militaryBuyer (x : MilitaryConstruction) :=
  militaryNonprofit x && (x.buyerIsNonprofit || x.buyerContractedToBuildForNonprofit)
def militaryMaterials (x : MilitaryConstruction) :=
  x.necessaryToBuildOrEquip && x.incorporated && x.transferredAsPartOfGift
def giftedBuilding (x : MilitaryConstruction) : Products.FacilityGift :=
  ⟨x.bought,x.offerAccepted,x.facilityAccepted,militaryBuyer x,
   x.purchasedForBuyersUseInProject && militaryMaterials x,x.retailerSubjectToCollection,
   x.buyerProvidedPrescribedCertificate && x.sellerRetainedAndProducedOnRequest,x.differentUse.isSome⟩
def defensePurchase (x : MilitaryConstruction) :=
  x.offerAccepted.valid && x.bought.valid && x.facilityAccepted.valid && Products.constructionExempt (giftedBuilding x)
def buildingCertificateMisuse (x : MilitaryConstruction) :=
  x.bought.valid && 2019 ≤ x.bought.year && x.bought.year < 2025 && x.buyerProvidedPrescribedCertificate &&
    x.differentUse.any fun d => d.valid && x.bought.stamp ≤ d.stamp
def veteransBuildingRows (src : String) (x : MilitaryConstruction) : Plan RegionalEffect :=
  let c := buildingCertificateMisuse x
  let a := retailCriterion
  ⟨src,[retailExempt (defensePurchase x),regionalRow true "Apply building, facility and purchaser definitions.",
    a (militaryMaterials x),a x.necessaryToBuildOrEquip,a x.incorporated,a x.transferredAsPartOfGift,
    regionalRow (!(militaryMaterials x)) "Mere use of tools or equipment on the project insufficient.",
    a (militaryLocation x),a (x.inCalifornia && x.careOrTemporaryPatientFamilyResidenceOnUSBase),
    a (x.inCalifornia && x.vaCenterOrTemporaryResidenceOfPatientFamilies),a (militaryNonprofit x),a (militaryBuyer x),
    a (militaryNonprofit x && x.buyerIsNonprofit),a (militaryNonprofit x && x.buyerContractedToBuildForNonprofit),
    a (x.offerAccepted.valid && x.bought.valid && x.facilityAccepted.valid &&
       x.offerAccepted.stamp < x.bought.stamp && x.bought.stamp ≤ x.facilityAccepted.stamp),
    regionalRow x.retailerSubjectToCollection "Buyer must furnish certificate. Retailer must keep and produce on request." ++
      a (giftedBuilding x).certificateFurnishedAndRetained,
    deemedSaleAtCost c (x.differentUse.getD x.bought) x.cost ++ regionalRow c "Applicable interest also due."]⟩

def misuseOfExcise (amount : Nat) : FuelRefundClaim := ⟨true,true,true,false,false,amount,100000,0,true,true,true⟩
def militaryResidence : MilitaryConstruction :=
  ⟨true,true,false,true,true,false,true,true,true,true,true,⟨2024,7,1⟩,⟨2024,12,31⟩,⟨2024,12,31⟩,
    true,true,true,none,150000⟩
theorem certificate_cost_and_dates :
    defensePurchase militaryResidence = true ∧
    defensePurchase {militaryResidence with bought := militaryResidence.offerAccepted} = false ∧
    buildingCertificateMisuse {militaryResidence with
      sellerRetainedAndProducedOnRequest := false,differentUse := some ⟨2025,2,1⟩} = true ∧
    section6009Use {licensedCode with onlyInstallOrDeployForUseSolelyOutside6052Or6201_55 := true} = true ∧
    fuelFalsePenalty (misuseOfExcise 2000) = 50000 ∧
    fuelFalsePenalty (misuseOfExcise 6000000) = 60000 := by decide +kernel
end TaxLaw.StateProcedureLaw
