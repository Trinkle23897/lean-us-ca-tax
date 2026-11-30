import TaxLaw.CapitalizeOrDeduct
import TaxLaw.CorporateExcise
import TaxLaw.CompanyDistributions
namespace TaxLaw.CompanyGroupLaw
open Lean
open SpecialExcise (Repurchase grossFMV corporateExceptions buybackCents)
open Markets (Fraction)

inductive Consideration where
   | money | securities | otherProperty | distributingCompanyStock | rightsToSuchStock
   deriving Repr,ToJson,FromJson,DecidableEq

structure Exchange where
  payment : Consideration
  acquiresOwnSharesFromShareholder : Bool
  retiredCanceledOrTreasury : Bool
  deriving Repr,ToJson,FromJson

def propertyOrRedemption (x : Exchange) :=
    Payout.meaning (if x.payment==.distributingCompanyStock || x.payment==.rightsToSuchStock
                   then .ownStockOrRights else .usual x.acquiresOwnSharesFromShareholder)

theorem shares_and_rights_exception (x : Exchange) (v : Bool × Bool) :
    some (propertyOrRedemption x)=some v ↔
    (v.1 ↔ x.payment≠.distributingCompanyStock ∧ x.payment≠.rightsToSuchStock) ∧
    (v.2 ↔ v.1 ∧ x.acquiresOwnSharesFromShareholder) := by
    cases v;cases h : x.payment <;> simp [propertyOrRedemption,h,Payout.meaning] <;> grind

inductive Listing where
   | unlisted | domestic | applicableForeign | coveredSurrogateInApplicableYear
   deriving Repr,ToJson,FromJson,DecidableEq

/-- For an affiliate purchase the ratios are attributed vote
    and value, or capital and profits. No §7874 overlap assumed. -/
structure AcquiredShares where
  market : Listing
  ownRedemption : Exchange
  secretaryFindsSimilar : Bool
  purchasedByCorporateOrPartnershipAffiliate : Bool
  voteOrCapital : Fraction
  valueOrProfits : Fraction
  fromOutsideGroup : Bool
  affiliateForeignCorporationOrForeignPartnershipWithoutDomesticPartner : Bool
  deriving Repr,ToJson,FromJson

inductive LiableForBuyback where
  | noRepurchase | coveredIssuerAnnualNetting | affiliateOnlyItsEmployeeIssuances
  | expatriatedEntityOnlyItsEmployeeIssuances
  deriving Repr,ToJson,DecidableEq

def purchasedDirectly (x : AcquiredShares) :=
   (propertyOrRedemption x.ownRedemption).2 || x.secretaryFindsSimilar

def byAffiliate (x : AcquiredShares) :=
   x.purchasedByCorporateOrPartnershipAffiliate &&
     (2*x.voteOrCapital.owned>x.voteOrCapital.total || 2*x.valueOrProfits.owned>x.valueOrProfits.total)

def chargeIssuer (x : AcquiredShares) : Option LiableForBuyback :=
   if !x.voteOrCapital.valid || !x.valueOrProfits.valid then none else
   let issuer := purchasedDirectly x
   let related := byAffiliate x
   some (match x.market with
    | .unlisted => .noRepurchase
    | .domestic => if issuer || (related && x.fromOutsideGroup) then .coveredIssuerAnnualNetting else .noRepurchase
    | .applicableForeign =>
       if related && x.fromOutsideGroup && !x.affiliateForeignCorporationOrForeignPartnershipWithoutDomesticPartner
       then .affiliateOnlyItsEmployeeIssuances else .noRepurchase
    | .coveredSurrogateInApplicableYear =>
       if issuer || related then .expatriatedEntityOnlyItsEmployeeIssuances else .noRepurchase)

def majorityPurchase (x : AcquiredShares) :=
    x.purchasedByCorporateOrPartnershipAffiliate ∧
    (x.voteOrCapital.total<2*x.voteOrCapital.owned ∨ x.valueOrProfits.total<2*x.valueOrProfits.owned)
    deriving Decidable

def issuerObligation (x : AcquiredShares) : LiableForBuyback :=
   if x.market=.domestic ∧ (purchasedDirectly x ∨ (x.fromOutsideGroup ∧ majorityPurchase x)) then
       .coveredIssuerAnnualNetting
   else if x.market=.applicableForeign ∧ x.fromOutsideGroup ∧ majorityPurchase x ∧
            ¬x.affiliateForeignCorporationOrForeignPartnershipWithoutDomesticPartner then
       .affiliateOnlyItsEmployeeIssuances
   else if x.market=.coveredSurrogateInApplicableYear ∧ (purchasedDirectly x ∨ majorityPurchase x) then
       .expatriatedEntityOnlyItsEmployeeIssuances
   else .noRepurchase

theorem repurchaser_and_netting_scope (x : AcquiredShares) (v : LiableForBuyback) :
    chargeIssuer x=some v ↔ x.voteOrCapital.valid ∧ x.valueOrProfits.valid ∧ v=issuerObligation x := by
   have m : byAffiliate x ↔ majorityPurchase x := by simp [majorityPurchase,byAffiliate]
   cases k : x.market <;> simp [chargeIssuer,issuerObligation,m,k] <;> grind

def taxOnRedemptions (x : Repurchase) : Option Nat :=
    if corporateExceptions x>grossFMV x then none else some (buybackCents x)

theorem gross_threshold_then_net (x : Repurchase) (cents : Nat) :
    taxOnRedemptions x=some cents ↔ corporateExceptions x≤grossFMV x ∧
      cents=(if x.domesticEstablishedMarket ∧ ¬x.fundREITorRIC ∧ 1000000<grossFMV x then
       grossFMV x-(x.qualifyingNewIssuance+corporateExceptions x) else 0) := by
   simp [taxOnRedemptions,buybackCents];grind

def buysParent (major : Nat) : AcquiredShares :=
   ⟨.domestic,⟨.money,false,true⟩,false,true,⟨1,2⟩,⟨major,10000⟩,true,false⟩
end TaxLaw.CompanyGroupLaw
