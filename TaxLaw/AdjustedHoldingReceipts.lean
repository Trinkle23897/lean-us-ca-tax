import TaxLaw.SoftwareRoyaltyThreshold

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Norm clause)

-- Gross categories are disjoint. Stock values include §544 attribution.
-- Deduction figures are already allowable and allocated to this category.
structure PropertyReceipts where
  gross : Nat := 0
  depreciationAndAmortization : Nat := 0
  tangiblePersonalPropertyCustomarilyHeldAtMostThreeYears : Nat := 0
  depletion : Nat := 0
  propertyTax : Nat := 0
  severanceTax : Nat := 0
  interest : Nat := 0
  rent : Nat := 0
  deriving Repr, FromJson, ToJson
def rentalDepreciation (p : PropertyReceipts) :=
  p.depreciationAndAmortization-p.tangiblePersonalPropertyCustomarilyHeldAtMostThreeYears
def rentalCosts (p : PropertyReceipts) := rentalDepreciation p + p.propertyTax + p.interest + p.rent
def mineralCosts (p : PropertyReceipts) :=
  p.depreciationAndAmortization+p.depletion+p.propertyTax+p.severanceTax+p.interest+p.rent
def adjustedMineral (p : PropertyReceipts) := p.gross-mineralCosts p

structure Investment where
  ordinaryDividends : Nat := 0
  qualifyingCFC : Nat := 0
  annuitiesAndResidualRoyalties : Nat := 0
  ordinaryInterest : Nat := 0
  interestOnOrdinaryRealtySalesToCustomers : Nat := 0
  maritimeReserveInterest : Nat := 0
  qualifyingBrokerOrDealer : Bool := false
  inventoryInterest : Nat := 0
  marginInterest : Nat := 0
  securedFinancingInterest : Nat := 0
  primaryMarketDealerTreasuryInterest : Nat := 0
  condemnationJudgmentAndTaxRefundInterest : Nat := 0
  deriving Repr, FromJson, ToJson
def specialInterest (i : Investment) := i.inventoryInterest+i.marginInterest+i.securedFinancingInterest
def removedInterest (i : Investment) := i.primaryMarketDealerTreasuryInterest+i.condemnationJudgmentAndTaxRefundInterest
def investmentIncome (i : Investment) :=
  i.ordinaryDividends + i.annuitiesAndResidualRoyalties + i.ordinaryInterest +
    if i.qualifyingBrokerOrDealer then 0 else specialInterest i

structure TradeCosts where
  otherwise162 : Nat := 0
  shareholderPersonalServiceCompensation : Nat := 0
  specificallyDeductibleElsewhere : Nat := 0
  deriving Repr, FromJson, ToJson
def tradeCosts (p : TradeCosts) :=
  p.otherwise162-p.shareholderPersonalServiceCompensation-p.specificallyDeductibleElsewhere

structure Copyrights where
  -- Include treaty-protected title 17 works, their performing rights and
  -- films outside (a)(5). Separately classify software under (d).
  receipts : Nat := 0
  fromAnyShareholderCreation : Nat := 0
  fromCreatorsOwningOverTenPercent : Nat := 0
  dividendFromOtherwiseQualifiedHalfVoteHalfValueIssuer : Nat := 0
  allocableTradeCosts : TradeCosts := {}
  royaltiesPaidOrAccrued : Nat := 0
  paymentsIncludedInTradeCosts : Nat := 0
  allowableDepreciation167 : Nat := 0
  deriving Repr, FromJson, ToJson

structure Producer where
  interestAcquiredBeforeSubstantialCompletion : Nat := 0
  profitShareAttributableToActiveProduction : Nat := 0
  deriving Repr, FromJson, ToJson
def producedRents (p : Producer) :=
  p.interestAcquiredBeforeSubstantialCompletion+p.profitShareAttributableToActiveProduction

structure Performer where
  namedOrDescribedOrDesignableByOthers : Bool
  peakAttributedValue : Nat
  totalThen : Nat
  serviceReceipts : Nat
  dispositionReceipts : Nat
  deriving Repr, FromJson, ToJson
def sufficientStake (stake total : Nat) := 0 < total && 4*stake ≥ total
def qualifyingService (s : Performer) :=
  s.namedOrDescribedOrDesignableByOthers && sufficientStake s.peakAttributedValue s.totalThen

structure Nonlife where
  gross832b1 : Int
  incurredLoss832b5 : Nat
  incurredExpense832b6 : Nat
  exemptInterest832c7 : Nat
  deriving Repr, FromJson, ToJson
def adjusted832 (x : Nonlife) := x.gross832b1 + x.incurredLoss832b5 + x.incurredExpense832b6 - x.exemptInterest832c7

structure CharacterBook where
  gross : Nat
  insurance : Option Nonlife := none
  capitalDispositionGains : Nat := 0
  other1231bGains : Nat := 0
  investment : Investment := {}
  software : SoftwareHistory
  inactiveSoftwareWouldBeCopyright : Bool := false
  regularRents : PropertyReceipts := {}
  -- All or no use receipts from individuals with at least this stake.
  ownerUse : PropertyReceipts := {}
  peakAttributedValueEntitledUser : Nat := 0
  outstandingAtPeak : Nat := 1
  intangibleUnder543a6Cii : Nat := 0
  manufacturedTangibleSameTypeSubstantial : PropertyReceipts := {}
  mineralsIncludingProductionPayments : PropertyReceipts := {}
  workingInterestOilOrGas : PropertyReceipts := {}
  costs162 : TradeCosts := {}
  copyright : Copyrights := {}
  film : Producer := {}
  performers : List Performer := []
  estatesAndTrustsJ : Nat := 0
  dividends : DividendPeriod
  net545BeforeDividends : Int
  disjointCategoriesAndCrossComputationsVerified : Bool
  deriving Repr, FromJson, ToJson

def grossIncome (b : CharacterBook) := (b.insurance.map adjusted832).getD (Int.ofNat b.gross)
def ordinary (b : CharacterBook) := (grossIncome b - b.capitalDispositionGains - b.other1231bGains).toNat
def distributed (b : CharacterBook) := rentalDividendFifths b.dividends b.net545BeforeDividends
def exemptSoftware (b : CharacterBook) := licensedActive b.software (ordinary b) (distributed b)
def inactiveSoftware (b : CharacterBook) := if exemptSoftware b then 0 else b.software.licenseRoyalties
def copyrights (b : CharacterBook) :=
  b.copyright.receipts + if b.inactiveSoftwareWouldBeCopyright then inactiveSoftware b else 0
def passive (b : CharacterBook) :=
  investmentIncome b.investment + if b.inactiveSoftwareWouldBeCopyright then 0 else inactiveSoftware b
def filmIncluded (b : CharacterBook) :=
  if 2*producedRents b.film ≥ ordinary b then 0 else producedRents b.film
def namedAmounts (b : CharacterBook) (get : Performer → Nat) :=
  ((b.performers.filter qualifyingService).map get).sum
def fixedIncome (b : CharacterBook) :=
  passive b + filmIncluded b + namedAmounts b Performer.serviceReceipts +
    namedAmounts b Performer.dispositionReceipts + b.estatesAndTrustsJ
def mineral (b : CharacterBook) := adjustedMineral b.mineralsIncludingProductionPayments
def forRentTest (b : CharacterBook) := fixedIncome b + copyrights b + mineral b
def userOtherIncome (b : CharacterBook) := forRentTest b - b.intangibleUnder543a6Cii
def userProperty (b : CharacterBook) :=
  sufficientStake b.peakAttributedValueEntitledUser b.outstandingAtPeak && 10*userOtherIncome b > ordinary b
def userIncome (b : CharacterBook) := if userProperty b then b.ownerUse.gross else 0
def rental (b : CharacterBook) (part : PropertyReceipts → Nat) :=
  part b.regularRents + if userProperty b then 0 else part b.ownerUse
def rentsGross (b : CharacterBook) := rental b (·.gross) + b.investment.interestOnOrdinaryRealtySalesToCustomers
def rentRemoval (b : CharacterBook) := min (rentsGross b) (rental b rentalCosts)
def rentsNet (b : CharacterBook) := rentsGross b - rentRemoval b
def royaltyRemoval (b : CharacterBook) :=
  let m := b.mineralsIncludingProductionPayments
  let w := b.workingInterestOilOrGas
  min m.gross (mineralCosts m) + min w.gross (mineralCosts w)
def manufactureRemoval (b : CharacterBook) :=
  min b.manufacturedTangibleSameTypeSubstantial.gross (rentalCosts b.manufacturedTangibleSameTypeSubstantial)
def grossAdjusted (b : CharacterBook) :=
  ordinary b - removedInterest b.investment - rentRemoval b - royaltyRemoval b - manufactureRemoval b

theorem use_and_rent_disjoint (b : CharacterBook) :
    userIncome b + rentsGross b =
      b.regularRents.gross + b.ownerUse.gross + b.investment.interestOnOrdinaryRealtySalesToCustomers := by
  simp only [userIncome, rentsGross, rental]
  split <;> omega
theorem royalties_separate_caps (b : CharacterBook) :
    royaltyRemoval b + mineral b + adjustedMineral b.workingInterestOilOrGas =
      b.mineralsIncludingProductionPayments.gross + b.workingInterestOilOrGas.gross := by
  simp only [royaltyRemoval, mineral, adjustedMineral]
  omega

def forMineralTest (b : CharacterBook) := fixedIncome b + copyrights b + rentsNet b + userIncome b
def forCopyrightTest (b : CharacterBook) :=
  fixedIncome b - b.copyright.dividendFromOtherwiseQualifiedHalfVoteHalfValueIssuer +
    b.copyright.fromCreatorsOwningOverTenPercent + rentsNet b + mineral b + userIncome b
def qualifyingCopyrightCosts (c : Copyrights) := tradeCosts c.allocableTradeCosts-c.paymentsIncludedInTradeCosts
def adjustedCopyrightBase (b : CharacterBook) :=
  ordinary b-b.copyright.royaltiesPaidOrAccrued-b.copyright.allowableDepreciation167
def exemptRent (b : CharacterBook) :=
  2*rentsNet b ≥ grossAdjusted b && 2*distributed b + ordinary b ≥ 10*forRentTest b
def exemptMineral (b : CharacterBook) :=
  2*mineral b ≥ grossAdjusted b && 10*forMineralTest b ≤ ordinary b &&
    100*tradeCosts b.costs162 ≥ 15*grossAdjusted b
def exemptCopyright (b : CharacterBook) :=
  2*(copyrights b-b.copyright.fromAnyShareholderCreation) ≥ ordinary b &&
    10*forCopyrightTest b ≤ ordinary b &&
    4*qualifyingCopyrightCosts b.copyright ≥ adjustedCopyrightBase b
def holdingIncome (b : CharacterBook) :=
  fixedIncome b + userIncome b +
    (if exemptRent b then 0 else rentsNet b) +
    (if exemptMineral b then 0 else mineral b) +
    (if exemptCopyright b then 0 else copyrights b)
-- Apply the same §563 incorporation check as calculateCompany to both
-- distribution thresholds, since software royalties can also change the
-- amount tested against rents.
def electionCharacterSettled (b : CharacterBook) :=
  let full := {b with dividends := {b.dividends with electedOnReturn := paidLater b.dividends}}
  (exemptSoftware b == exemptSoftware full) && (exemptRent b == exemptRent full)
def costHistoryResolved (s : SoftwareHistory) (gross : Nat) :=
  s.licenseRoyalties == 0 || s.relatedCorporationIn1504aGroupMeetsAllForSameSoftware ||
    !activeSoftware s || !softwareReceipts s gross || currentCosts s gross || softwareHistoryComplete s
theorem current_costs_suffice (s : SoftwareHistory) (gross : Nat) (meets : currentCosts s gross) :
    costHistoryResolved s gross := by simp [costHistoryResolved,meets]
def acceptableBook (b : CharacterBook) :=
  b.disjointCategoriesAndCrossComputationsVerified && dated b.dividends && electionCharacterSettled b &&
  ordinary b > 0 && holdingIncome b ≤ grossAdjusted b &&
  b.peakAttributedValueEntitledUser ≤ b.outstandingAtPeak &&
  b.performers.all (fun p => p.totalThen > 0 && p.peakAttributedValue ≤ p.totalThen) &&
  b.copyright.fromCreatorsOwningOverTenPercent ≤ b.copyright.fromAnyShareholderCreation &&
  b.copyright.fromAnyShareholderCreation ≤ copyrights b &&
  b.copyright.dividendFromOtherwiseQualifiedHalfVoteHalfValueIssuer ≤ b.investment.ordinaryDividends &&
  costHistoryResolved b.software (ordinary b)

end TaxLaw.CorporateEarningsLaw
