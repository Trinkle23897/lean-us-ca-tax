import TaxLaw.MarketEntries
import TaxLaw.CorporateExcise

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive MarketIssuer where
  | domestic | foreignIssuer | surrogateWithinPeriod | unlisted
  deriving Repr, BEq, ToJson, FromJson
structure AffiliateStockBuy where
  amount : Nat
  partnership : Bool
  ownershipBP : Nat
  fromOutsideGroup : Bool
  foreignPurchaser : Bool
  partnershipDomesticBP : Nat := 0
  electedTransitionalFivePercentOn : Option California.Date := none
  deriving Repr, ToJson, FromJson
def specifiedBuyer (a : AffiliateStockBuy) : Bool := a.ownershipBP > 5000
def affiliateMinimumBP (a : AffiliateStockBuy) :=
  if a.electedTransitionalFivePercentOn.any (fun d => d.valid && d.stamp > 20240412 && d.stamp < 20251124)
    then 500 else 1000

def affiliateScope4501 (k : MarketIssuer) (a : AffiliateStockBuy) :=
  specifiedBuyer a && (k == .surrogateWithinPeriod || a.fromOutsideGroup) &&
    (k != .foreignIssuer || !a.foreignPurchaser || (a.partnership && a.partnershipDomesticBP ≥ affiliateMinimumBP a))

structure BuybackYear where
  kind : MarketIssuer
  directRedemptions : Nat
  similarAcquisitions : Nat
  affiliateTransactions : List AffiliateStockBuy
  otherApplicableAffiliatesForThresholdOnly : Nat := 0
  reorganizationExcluded : Nat := 0
  contributedToEligiblePlans : Nat := 0
  ordinaryCourseDealer : Nat := 0
  dividend : Nat := 0
  exemptRICorREIT : Bool := false
  qualifyingIssuance : Nat := 0
  applicableEmployeesOnly : Nat := 0
  domesticCompany : Option Corp.Corporation2025 := none
  deriving Repr, ToJson, FromJson

def book4501 (x : BuybackYear) : SpecialExcise.Repurchase :=
  let issuer := if x.kind == .foreignIssuer then 0 else x.directRedemptions+x.similarAcquisitions
  let affiliates := x.affiliateTransactions.filter (affiliateScope4501 x.kind)
  ⟨x.kind != .unlisted,x.exemptRICorREIT,issuer,(affiliates.map AffiliateStockBuy.amount).sum,
   x.reorganizationExcluded,x.contributedToEligiblePlans,x.ordinaryCourseDealer,x.dividend,
   if x.kind == .domestic then x.qualifyingIssuance else x.applicableEmployeesOnly⟩
def threshold4501 (x : BuybackYear) :=
  SpecialExcise.grossFMV (book4501 x) +
    if x.kind == .foreignIssuer then x.otherApplicableAffiliatesForThresholdOnly else 0

def repurchaseDue (x : BuybackYear) :=
  let b := book4501 x
  if x.kind == .foreignIssuer && !x.exemptRICorREIT && threshold4501 x > 1000000
  then SpecialExcise.grossFMV b-SpecialExcise.corporateExceptions b-b.qualifyingNewIssuance
  else SpecialExcise.buybackCents b
structure RepurchaseTotal where
  thresholdBasis : Nat
  buyerGross : Nat
  issuance : Nat
  dutyCents : Nat
  company : Option SpecialExcise.Issuer
  deriving Repr, DecidableEq, ToJson
def settleRepurchase (x : BuybackYear) : Option RepurchaseTotal := do
  let b := book4501 x
  let gross := SpecialExcise.grossFMV b
  guard (SpecialExcise.corporateExceptions b ≤ gross &&
    x.affiliateTransactions.all (fun a => a.ownershipBP ≤ 10000 && a.partnershipDomesticBP ≤ 10000))
  let company ← match x.domesticCompany with
    | none => some none
    | some c => if x.kind != MarketIssuer.domestic then none else
      (SpecialExcise.issuer ⟨c,b,true⟩).toOption.map some
  return ⟨threshold4501 x,gross,b.qualifyingNewIssuance,repurchaseDue x,company⟩

def purchases4501Rows (x : BuybackYear) : TradeRows :=
  let b := book4501 x
  let market := b.domesticEstablishedMarket
  let domestic := x.kind == .domestic
  let foreignIssuer := x.kind == .foreignIssuer
  let migrated := x.kind == .surrogateWithinPeriod
  let tax (t : Bool) := ratioIf t (repurchaseDue x) 100
  let purchases (partnership : Bool) := valueIf market
    (((x.affiliateTransactions.filter (fun a => affiliateScope4501 x.kind a && a.partnership == partnership)).map AffiliateStockBuy.amount).sum)

  List.flatten
    [[[tax market],
      [tax domestic],
      [valueIf market (SpecialExcise.grossFMV b)],
      [valueIf market (SpecialExcise.grossFMV b)],
      [valueIf (domestic || migrated) x.directRedemptions],
      [valueIf (domestic || migrated) x.similarAcquisitions],
      [valueIf market b.specifiedAffiliateFromOutsiders],
      [valueIf market b.specifiedAffiliateFromOutsiders],
      [purchases false],
      [purchases true],
      [valueIf domestic x.qualifyingIssuance]],
     List.replicate 3 [tax foreignIssuer],
     [[valueIf foreignIssuer x.applicableEmployeesOnly]],
     List.replicate 3 [tax migrated],
     [[valueIf migrated x.applicableEmployeesOnly],
      [tax (migrated || foreignIssuer)],
      [traceIf foreignIssuer "Applicable foreign issuer"],
      [traceIf migrated "Expatriated entity pays"],
      [traceIf migrated "Expatriated entity pays"],
      [valueIf market (SpecialExcise.corporateExceptions b)],
      [valueIf market x.reorganizationExcluded],
      [valueIf market x.contributedToEligiblePlans],
      [valueIf (threshold4501 x ≤ 1000000) 0, valueIf market (threshold4501 x)],
      [valueIf market x.ordinaryCourseDealer],
      [valueIf x.exemptRICorREIT 0],
      [valueIf market x.dividend]],
     List.replicate 3 [checkIf market "Confirm instrument classification and limitations on exceptions"],
     [[checkIf (foreignIssuer || migrated) "Apply section 58.4501-7"]]]


def foreignShareBuyer : BuybackYear :=
  {kind := .foreignIssuer, directRedemptions := 3000000, similarAcquisitions := 0,
   affiliateTransactions := [⟨500000,true,5001,true,true,1000,none⟩],
   otherApplicableAffiliatesForThresholdOnly := 500001, applicableEmployeesOnly := 20000}
def publicCompanyRepurchase : BuybackYear :=
  {kind := .domestic, directRedemptions := 1500000, similarAcquisitions := 0,
   affiliateTransactions := [], qualifyingIssuance := 1000000, domesticCompany := some Cases.company}
theorem foreign_buyer_group_threshold :
    repurchaseDue foreignShareBuyer = 480000 ∧
    repurchaseDue {foreignShareBuyer with otherApplicableAffiliatesForThresholdOnly := 500000} = 0 ∧
    repurchaseDue {foreignShareBuyer with affiliateTransactions := [⟨500000,true,5000,true,true,1000,none⟩]} = 0 :=
  by decide +kernel
theorem domestic_issuance_after_threshold : repurchaseDue publicCompanyRepurchase = 500000 := by decide +kernel

def repurchaseDutyCalcRule (k : String) (x : BuybackYear) : Option (Resolution RepurchaseTotal) := do
  guard (["US:4501"].contains k)
  let r ← settleRepurchase x
  return .onlyWhen true r r

theorem repurchaseDutyCalc_exact (k : String) (x : BuybackYear) (r : RepurchaseTotal) :
    resolve (repurchaseDutyCalcRule k) x = some r ↔ permits (repurchaseDutyCalcRule k) x r :=
  prescribed_effect _ _ _

inductive RepurchaseIssue where
  | purchases4501 (facts : BuybackYear)
  deriving Repr, ToJson, FromJson

def repurchaseDutyPlan : RepurchaseIssue → Plan TradeEffect
  | .purchases4501 x => ⟨"US:4501",purchases4501Rows x⟩

abbrev repurchaseDutyRule := readPlan repurchaseDutyPlan
theorem repurchaseDuty_cases (k : String) (x : RepurchaseIssue) (v : Judgments TradeEffect) :
    resolve (repurchaseDutyRule k) x = some v ↔ permits (repurchaseDutyRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
