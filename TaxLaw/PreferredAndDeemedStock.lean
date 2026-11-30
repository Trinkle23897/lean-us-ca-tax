import TaxLaw.DividendDeductionScreens
import TaxLaw.StockRights
import TaxLaw.DailyDiscount

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open CodeConstructionLaw (clause)

structure Premium where
  issue : Nat := 0
  redemption : Nat := 0
  fullYears : Nat := 0
  mandatoryOrPut : Bool := false
  remoteBeyondControl : Bool := false
  callable : Bool := false
  callMoreLikelyThanNot : Bool := false
  solelyEarlyPaymentPenalty : Bool := false
  periods1272 : List Markets.Accrual := []
  deriving Repr, FromJson, ToJson
def excessPremium (p : Premium) :=
  decide (400*(p.redemption-p.issue) > p.redemption*p.fullYears)
def premiumDistributed (p : Premium) :=
  excessPremium p && ((p.mandatoryOrPut && !p.remoteBeyondControl) ||
    (p.callable && p.callMoreLikelyThanNot && !p.solelyEarlyPaymentPenalty))
def accruedStock (ps : List Markets.Accrual) := (ps.map Markets.newInterest).sum
theorem premium_equal_not_distributed (p : Premium)
    (eq : 400*(p.redemption-p.issue) = p.redemption*p.fullYears) :
    premiumDistributed p = false := by simp [premiumDistributed,excessPremium,eq]

structure StrippedShare where
  limitedPreferredWithoutSignificantGrowth : Bool := false
  fixedRedemption : Option Nat := none
  separatedUnpayableDividend : Bool := false
  acquisitionOrOriginalPurchase : Date := ⟨2025,1,1⟩
  takesBasisOfQualifyingPurchaser : Bool := false
  soldStrippedRights : Option Date := none
  basisAtSeparation : Nat := 0
  costAtPurchase : Nat := 0
  enteringBasis : Nat := 0
  heldDuringYear : Bool := false
  periods1272 : List Markets.Accrual := []
  deriving Repr, FromJson, ToJson
def stripDate (s : StrippedShare) := s.soldStrippedRights.getD s.acquisitionOrOriginalPurchase
def stripPrice (s : StrippedShare) :=
  if s.soldStrippedRights.isSome then s.basisAtSeparation else s.costAtPurchase
def eligibleStrip (s : StrippedShare) :=
  s.limitedPreferredWithoutSignificantGrowth && s.fixedRedemption.isSome &&
    s.separatedUnpayableDividend && (stripDate s).stamp > 19930430
def grossStrip (s : StrippedShare) := s.fixedRedemption.getD 0 - stripPrice s
def annualStrip (s : StrippedShare) :=
  if eligibleStrip s && s.heldDuringYear then accruedStock s.periods1272 else 0

inductive StockEvent where
  | ownShare | right | conversion | redemptionPrice | redemption301 | recapOrEquivalent | premiumOnly
  deriving Repr, FromJson, ToJson, DecidableEq
structure StockPayout where
  event : StockEvent
  fmv : Nat
  withRespectToStockOrCoveredInterest : Bool
  holderOfRightOrConvertible : Bool := false
  interestIncreasedUnderRegulations : Bool := false
  holderMayElectStock : Bool := false
  holderMayElectProperty : Bool := false
  propertyForSome : Bool := false
  othersProportionallyIncreased : Bool := false
  preferredToSomeCommon : Bool := false
  commonToOtherCommon : Bool := false
  onPreferred : Bool := false
  soleConvertibleProtectionAgainstSplitOrStockDividend : Bool := false
  convertiblePreferredPaid : Bool := false
  disproportionalityDisprovedToSecretary : Bool := false
  premium : Premium := {}
  stripped : StrippedShare := {}
  reorganization : Bool := false
  gift : Bool := false
  compensation : Bool := false
  deriving Repr, FromJson, ToJson
def literalStock (x : StockPayout) := x.event == .ownShare || x.event == .right
def deemedStock (x : StockPayout) :=
  if x.event == .premiumOnly then premiumDistributed x.premium
  else !literalStock x && x.interestIncreasedUnderRegulations
def distributed305 (x : StockPayout) :=
  x.withRespectToStockOrCoveredInterest && (literalStock x || deemedStock x)
def tests305 (x : StockPayout) : Payout.StockDividend :=
  ⟨x.holderMayElectStock && x.holderMayElectProperty,x.propertyForSome && x.othersProportionallyIncreased,
   x.preferredToSomeCommon && x.commonToOtherCommon,
   x.event == .premiumOnly || (x.onPreferred && !x.soleConvertibleProtectionAgainstSplitOrStockDividend),
   x.convertiblePreferredPaid && !x.disproportionalityDisprovedToSecretary⟩
def treated301 (x : StockPayout) := distributed305 x && Payout.ordinary301 (tests305 x)
def excluded305 (x : StockPayout) :=
  distributed305 x && !treated301 x && !x.compensation && !x.reorganization
def stockAmount (x : StockPayout) :=
  if x.event == .premiumOnly then accruedStock x.premium.periods1272 else x.fmv
def valid305 (x : StockPayout) :=
  let s := x.stripped
  let p := x.premium
  (stripDate s).valid && s.periods1272.all Markets.validAccrual &&
    p.periods1272.all Markets.validAccrual && annualStrip s ≤ grossStrip s &&
    accruedStock p.periods1272 ≤ p.redemption-p.issue

def simpleShare : StockPayout :=
  {event := .ownShare, fmv := 5000, withRespectToStockOrCoveredInterest := true}
def mandatoryStock (issue : Nat) : StockPayout :=
  let p : Premium := {issue,redemption := 4000,fullYears := 1,mandatoryOrPut := true}
  {simpleShare with event := .premiumOnly, premium := p}
theorem constructive_dividend_boundary :
    ¬distributed305 (mandatoryStock 3990) ∧ treated301 (mandatoryStock 3989) ∧
    excluded305 simpleShare ∧
    treated301 {simpleShare with holderMayElectStock := true,holderMayElectProperty := true} :=
  by decide +kernel

def stockRows (x : StockPayout) : List Finding :=
  let ok := valid305 x
  let paid := ok && distributed305 x
  let p := x.premium
  let s := x.stripped
  let t := tests305 x
  let strip := ok && eligibleStrip s
  let premium := ok && x.event == .premiumOnly
  let named := fun yes => amountIf (paid && yes) (stockAmount x)
  [[clause (paid ∧ ¬x.reorganization ∧ ¬x.compensation) (treated301 x) (.dollars 0),
    clause (¬ok) False (.review "Check dates, preferred terms, constructive distributions and OID allocation.")],
   named (treated301 x), named t.cashOrPropertyOptionAnyOwner,
   instructionIf (paid && x.holderMayElectStock) "Stock is available at a shareholder's election.",
   instructionIf (paid && x.holderMayElectProperty) "Property is available at a shareholder's election.",
   named t.somePropertyAndOthersIncreasedProportion,
   instructionIf (paid && x.propertyForSome) "Some holders receive property in the series.",
   instructionIf (paid && x.othersProportionallyIncreased) "Other holders increase their proportionate interests.",
   named t.mixedCommonAndPreferredToCommonOwners,
   instructionIf (paid && x.preferredToSomeCommon) "Some common holders receive preferred stock.",
   instructionIf (paid && x.commonToOtherCommon) "Other common holders receive common stock.",
   [clause (paid ∧ (x.onPreferred ∨ premium)) x.soleConvertibleProtectionAgainstSplitOrStockDividend
     (.dollars (stockAmount x))],
   [clause (paid ∧ x.convertiblePreferredPaid) x.disproportionalityDisprovedToSecretary (.dollars (stockAmount x))],
   named (deemedStock x), shareIf (premium && p.mandatoryOrPut) (p.redemption*p.fullYears) 400,
   instructionIf (premium && p.callable) "A call alone does not exclude a constructive distribution.",
   amountIf (premium && premiumDistributed p) (accruedStock p.periods1272),
   instructionIf (x.event == .right) "Include stock rights.",
   instructionIf x.holderOfRightOrConvertible "Include rights and convertible-security holders under (b) and (c).",
   amountIf strip (grossStrip s), amountIf strip (s.fixedRedemption.getD 0), amountIf strip (stripPrice s),
   instructionIf (strip && s.takesBasisOfQualifyingPurchaser) "Apply to a transferee tracing basis to the purchaser.",
   amountIf strip (s.enteringBasis+annualStrip s),
   [clause (strip ∧ s.soldStrippedRights.isSome) False (.date (stripDate s)),
    clause (strip ∧ s.soldStrippedRights.isSome) False (.dollars (stripPrice s))],
   amountIf strip (annualStrip s),
   instructionIf strip "Apply the stripped preferred-stock definitions.",
   instructionIf s.separatedUnpayableDividend "Ownership of a dividend has separated before payment became due.",
   instructionIf (s.limitedPreferredWithoutSignificantGrowth && s.fixedRedemption.isSome) "Qualifying stock terms.",
   instructionIf s.limitedPreferredWithoutSignificantGrowth "Limited preference without significant participation.",
   amountIf s.fixedRedemption.isSome (s.fixedRedemption.getD 0),
   [clause strip False (.date (stripDate s))],
   [clause strip False (.date s.acquisitionOrOriginalPurchase)],
   instructionIf (strip && !s.takesBasisOfQualifyingPurchaser) "Acquisition does not trace seller basis.",
   instructionIf s.separatedUnpayableDividend "Review stripped account or entity interests under §1286(e).",
   instructionIf (x.gift || x.compensation || x.reorganization) "Apply the special transaction provisions.",
   instructionIf x.reorganization "Apply §§351 and following.", instructionIf x.gift "Apply §§2501 and following.",
   instructionIf x.compensation "Recognize compensation under §61(a)(1)."]
end TaxLaw.CorporateEarningsLaw
