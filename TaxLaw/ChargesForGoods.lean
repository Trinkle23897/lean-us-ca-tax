import TaxLaw.ReceiptComponents
namespace TaxLaw.GoodsLaw
open Lean
open Shops (LevyKind)
inductive TaxLine where
 | usRetailNonmanufacturer
 | gasolineProductionOrImportOrOtherManufacturer (under4081Or4091 directRefundOrCreditCertified valid6245point5 : Bool)
 | caGasolinePart2 | caDieselPart31
 | caLocal (coveredLocalOrTransit retailOrUseAtStatedPercentage : Bool)
 | motorCoachOrHomeTaxOrFee (imposedAndPaidCA addedOrStatedPercentage : Bool)
 | caTribe (retailStatedPercent retailerSubstantiallyCompliant : Bool)
 | other
 deriving DecidableEq,Repr,ToJson,FromJson
def convertLine : TaxLine → LevyKind
 | .usRetailNonmanufacturer => .usRetailOrUse
 | .gasolineProductionOrImportOrOtherManufacturer u b c => .manufacturerExcise u (b || c)
 | .caGasolinePart2 => .caPart2
 | .caDieselPart31 => .caDiesel31
 | .caLocal a b => .local (a && b)
 | .motorCoachOrHomeTaxOrFee a b => .vehicleHomeCoach (a && b)
 | .caTribe a b => .tribe a b
 | .other => .other
def OmitFromMeasure : TaxLine → Prop
 | .usRetailNonmanufacturer | .caDieselPart31 => True
 | .gasolineProductionOrImportOrOtherManufacturer u b c => u ∧ (b ∨ c)
 | .caLocal a b | .motorCoachOrHomeTaxOrFee a b | .caTribe a b => a ∧ b
 | .caGasolinePart2 | .other => False
theorem relief_for_tax_charge (t : TaxLine) :
   Shops.excludedLevy (convertLine t) ↔ OmitFromMeasure t := by
  cases t <;> simp [statutory_tax_lines,convertLine,SeparatelyExcluded,OmitFromMeasure]
structure Movement where
   amount : Nat
   excavationToBuyerSpecifiedSite : Bool
   separate : Bool
   reasonable : Nat
   entireConsiderationForHaul : Bool
   deriving Repr,ToJson,FromJson
def omitted (f : Movement) := f.excavationToBuyerSpecifiedSite &&
   (f.entireConsiderationForHaul || (f.separate && f.amount ≤ f.reasonable))
structure ResaleCost where
    propertyCost : Nat
    boughtForOtherThanResale : Bool
    reimbursedVendorRequiredSalesTax : Bool
    paidUseTax : Bool
    resoldBeforeAnyUseExceptRetentionDemoDisplayHeldForSale : Bool
    takenUnderRegulations : Bool
    deriving Repr,ToJson,FromJson
def taxedEarlier (p : ResaleCost) :=
   p.boughtForOtherThanResale && (p.reimbursedVendorRequiredSalesTax || p.paidUseTax) &&
   p.resoldBeforeAnyUseExceptRetentionDemoDisplayHeldForSale && p.takenUnderRegulations
def DeductibleCost (c : ResaleCost) :=
   c.takenUnderRegulations ∧ c.boughtForOtherThanResale ∧ c.resoldBeforeAnyUseExceptRetentionDemoDisplayHeldForSale ∧
   (c.paidUseTax ∨ c.reimbursedVendorRequiredSalesTax)
theorem other_than_resale (p : ResaleCost) : taxedEarlier p ↔ DeductibleCost p := by
    unfold taxedEarlier DeductibleCost;grind
structure Invoice where
   ordinary : Retail.Price
   royaltiesAndPhysicalPart : Option Shops.Royalties
   unresolvedOrUnreasonableSeparateTTA : Bool
   distinctLevies : List (TaxLine × Nat)
   landfill : Movement
   salesTaxIncludedInMoney : Nat
   proofOfAddedAndNotAbsorbed1656point1 : Bool
   earlierPurchase : ResaleCost
   returned : Option Shops.Returned
   sellerOtherCostsNotSeparatelyCharged : Nat
   allAmountsDisjointPriceAndAllocationsVerified : Bool
   deriving Repr,ToJson,FromJson
def salesReimbursement (sale : Bool) (x : Invoice) :=
   if sale && x.proofOfAddedAndNotAbsorbed1656point1 then x.salesTaxIncludedInMoney else 0
def figures (sale : Bool) (x : Invoice) : Shops.Figures :=
    let returnedMoney := salesReimbursement sale x
    let p := x.ordinary
    ⟨{p with money := p.money-returnedMoney},x.royaltiesAndPhysicalPart,
      x.distinctLevies.map (fun z => (convertLine z.1,z.2)),x.landfill.amount,omitted x.landfill,
      returnedMoney,x.returned,x.earlierPurchase.propertyCost,sale && taxedEarlier x.earlierPurchase,
      x.allAmountsDisjointPriceAndAllocationsVerified⟩
def documented (sale : Bool) (x : Invoice) :=
   !x.unresolvedOrUnreasonableSeparateTTA && x.salesTaxIncludedInMoney ≤ x.ordinary.money &&
    (sale || x.salesTaxIncludedInMoney == 0) && Shops.validAccount (figures sale x)
end TaxLaw.GoodsLaw
