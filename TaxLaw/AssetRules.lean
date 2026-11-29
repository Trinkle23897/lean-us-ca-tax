import TaxLaw.SourceReading

namespace TaxLaw.Assets
open SourceReading

inductive Work where | newPatentDesignFormula | music | letter | otherCovered | uncategorized
  deriving DecidableEq

structure Asset where
  heldByTaxpayer : Bool
  inventoryOrOrdinaryCustomerSale : Bool
  depreciableOrRealUsedInTrade : Bool
  work : Work
  creatorOrBasisThroughCreator : Bool
  addresseeOrBasisThroughAddressee : Bool
  electOnSaleOfMusic : Bool
  ordinaryTradeReceivable : Bool
  governmentPublicationReceivedOtherThanAtPublicPriceOrReferenceBasis : Bool
  regularCustomerCommodityDealer : Bool
  commodityIndexCurrentObjectiveUncontrolledAndNotUnique : Bool
  stockEntityInterestDebtOr1256 : Bool
  secretarySatisfiedUnconnected : Bool
  timelyNondealerRecord : Bool
  ordinaryBusinessPrimarilyManagingSpecifiedRisks : Bool
  timelyHedgeRecord : Bool
  ordinaryBusinessSupplies : Bool

def selfCreated (ca : Bool) (x : Asset) :=
  x.work != .uncategorized && !(ca && x.work == .newPatentDesignFormula) &&
    (x.creatorOrBasisThroughCreator || (x.work == .letter && x.addresseeOrBasisThroughAddressee))

def music (x : Asset) := x.electOnSaleOfMusic && x.work == .music && x.creatorOrBasisThroughCreator

def derivative (x : Asset) :=
  x.regularCustomerCommodityDealer && x.commodityIndexCurrentObjectiveUncontrolledAndNotUnique &&
    !x.stockEntityInterestDebtOr1256 && !(x.secretarySatisfiedUnconnected && x.timelyNondealerRecord)

def excluded (ca : Bool) (x : Asset) :=
  (!music x && (x.inventoryOrOrdinaryCustomerSale || selfCreated ca x)) ||
    x.depreciableOrRealUsedInTrade || x.ordinaryTradeReceivable ||
    x.governmentPublicationReceivedOtherThanAtPublicPriceOrReferenceBasis || derivative x ||
    (x.ordinaryBusinessPrimarilyManagingSpecifiedRisks && x.timelyHedgeRecord) || x.ordinaryBusinessSupplies

-- This output is only characterization under §1221. Mismatch in
-- hedge identification and related-party rules require regulations.
def assetStatus (ca : Bool) (x : Asset) : Option Bool :=
  if x.ordinaryBusinessPrimarilyManagingSpecifiedRisks != x.timelyHedgeRecord then none
  else some (!excluded ca x)

def capitalAsset : Article "US:1221" := ⟨direct Asset.heldByTaxpayer (assetStatus false)⟩

theorem music_limited (x : Asset) (h : music x) :
    excluded false x = (x.depreciableOrRealUsedInTrade || x.ordinaryTradeReceivable ||
      x.governmentPublicationReceivedOtherThanAtPublicPriceOrReferenceBasis || derivative x ||
      (x.ordinaryBusinessPrimarilyManagingSpecifiedRisks && x.timelyHedgeRecord) || x.ordinaryBusinessSupplies) := by
  simp [excluded,h]

theorem code_difference (x : Asset) (k : x.work = .newPatentDesignFormula)
    (created : x.creatorOrBasisThroughCreator) : selfCreated false x = true ∧ selfCreated true x = false := by
  simp [selfCreated,k,created]

structure Patent where
  individual : Bool
  inventor : Bool
  paidCreatorBeforeActualReductionToPractice : Bool
  employerOrSpecialRelatedToCreator : Bool
  allSubstantialRightsOrUndividedPartOfAll : Bool
  legacyDeviseOrGift : Bool
  transfereeRelatedUnderModified267or707 : Bool

-- Apply §§267(b),(c),707(b) with 25% OR MORE and the special family
-- group (spouse, ancestors, lineal descendants). No fixed-price test.
def holderSale (x : Patent) := x.individual &&
  (x.inventor || (x.paidCreatorBeforeActualReductionToPractice && !x.employerOrSpecialRelatedToCreator)) &&
    x.allSubstantialRightsOrUndividedPartOfAll && !x.legacyDeviseOrGift

def longPatent (x : Patent) := holderSale x && !x.transfereeRelatedUnderModified267or707

theorem patent_branches (x : Patent) :
    Rules.Clauses (holderSale x) x.transfereeRelatedUnderModified267or707
      false true false (longPatent x) := by
  simp [Rules.Clauses,longPatent]; grind

def patentDisposition : Article "US:1235" :=
  ⟨checked holderSale Patent.transfereeRelatedUnderModified267or707 (fun _ => true) (fun _ => false)
     longPatent (by intro x h; simp [longPatent,h])⟩

inductive HoldingEvent where
  | exchangeIncluding1033or355 (basisCarries capitalOr1231 : Bool)
  | referenceToOtherPerson (wholeOrPartial : Bool)
  | wash (acquisitionCaused1091Denial : Bool)
  | distribution (basis307UnderRegulations : Bool)
  | exerciseRight (date : Date)
  | futuresCommodityOrSecurities (delivered capitalContract covered1256 : Bool)
  | death (passedAndBasis1014 withinYear : Bool)
  | transfer1040 (toQualifiedHeir withinYear : Bool)
  | replacement1042or1043 (causedAnyNonrecognition : Bool)
  | replacement1045or1397B (causedAnyNonrecognition purpose1202a2orc2A : Bool)
  | partnership | other

inductive HoldingEffect where
  | noSpecialTreatment | includePeriod | fromExercise (date : Date) | deemLong | apply735b
  deriving DecidableEq

def tack (yes : Bool) := if yes then HoldingEffect.includePeriod else .noSpecialTreatment

def holding : HoldingEvent → HoldingEffect
  | .exchangeIncluding1033or355 b k => tack (b && k)
  | .referenceToOtherPerson yes | .wash yes | .distribution yes
  | .replacement1042or1043 yes => tack yes
  | .exerciseRight d => .fromExercise d
  | .futuresCommodityOrSecurities del c reg => tack (del && c && !reg)
  | .death yes w | .transfer1040 yes w => if yes && w then .deemLong else .noSpecialTreatment
  | .replacement1045or1397B yes e => tack (yes && !e)
  | .partnership => .apply735b
  | .other => .noSpecialTreatment

def periods : Article "US:1223" := ⟨direct (fun _ => true) holding⟩

theorem two_purposes :
    holding (.replacement1045or1397B true false) = .includePeriod ∧
    holding (.replacement1045or1397B true true) = .noSpecialTreatment ∧
    holding (.death true true) = .deemLong := ⟨rfl,rfl,rfl⟩

inductive Paired where
  | longLoss (purchaseFullyRecognizedExchangeOrContract : Bool)
  | shortLoss (saleOrNewShortIncludingSecuritiesFutures : Bool)

structure Wash where
  closed : Date
  otherDate : Date
  paired : Paired
  identicalSecurityOrIncludedOption : Bool
  dealerOrdinary : Bool
  lossPerUnit : Nat
  soldUnits : Nat
  replacementUnits : Nat
  newCostPerUnit : Nat
  /-- Only for the taxable, acquired basis rule in (d). -/
  basisRuleApplies : Bool

def washMatches (x : Wash) :=
  let sign := match x.paired with | .longLoss b | .shortLoss b => b
  x.soldUnits > 0 && x.replacementUnits > 0 && x.lossPerUnit > 0 && sign && x.identicalSecurityOrIncludedOption && Trade.inWindow x.closed x.otherDate

def washTerms (x : Wash) :=
  let qty := min x.soldUnits x.replacementUnits
  (qty,qty*x.lossPerUnit,if x.basisRuleApplies then some (x.newCostPerUnit + x.lossPerUnit) else none,
    if x.replacementUnits < x.soldUnits then "match disposed units" else "match replacement units")

-- Single uniform loss and pair, matching identity determined under
-- regulations. Cash settlement alone does not bar the rule.
def washSale : Article "US:1091" :=
  ⟨checked washMatches Wash.dealerOrdinary (fun x => some (washTerms x)) (fun _ => none)
    (fun x => if x.dealerOrdinary then none else some (washTerms x)) (fun _ _ => rfl)⟩

theorem taxable_basis (before proceeds after : Nat) (loss : proceeds ≤ before) :
    ((after + (before-proceeds) : Nat) : Int) = (before:Int) + ((after:Int)-proceeds) := by omega

end TaxLaw.Assets
