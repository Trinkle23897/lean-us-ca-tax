import TaxLaw.AdjustedHoldingReceipts

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Norm Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def holdingRows (b : CharacterBook) : List (List (Norm Effect)) :=
  let valid := acceptableBook b
  let i := b.investment
  let r := b.copyright
  let d := b.dividends
  let money := fun n => [clause valid False (Effect.dollars n)]
  let includeItem := fun (excluded : Bool) n => [clause (valid ∧ n > 0) excluded (Effect.dollars n)]
  let test := fun (yes : Bool) msg => [clause (valid ∧ yes) False (Effect.instruction msg)]
  let dealer := fun n => [clause (valid ∧ i.qualifyingBrokerOrDealer) False (Effect.dollars n)]
  let mineralItems := fun (f : PropertyReceipts → Nat) =>
    [clause valid False (Effect.dollars (f b.mineralsIncludingProductionPayments)),
     clause valid False (Effect.dollars (f b.workingInterestOilOrGas))]
  let voting := sufficientStake b.peakAttributedValueEntitledUser b.outstandingAtPeak
  -- (a)(1) Passive receipts and exceptions.
  [[clause valid False (.dollars (holdingIncome b)),
    clause (¬valid) False (.review "Verify disjoint and properly adjusted gross categories, election, histories and attributed ownership.")],
   money (passive b),
   money i.interestOnOrdinaryRealtySalesToCustomers,
   money i.maritimeReserveInterest,
   money i.qualifyingCFC,
   [clause (valid ∧ exemptSoftware b) False (.dollars b.software.licenseRoyalties)],
   dealer (specialInterest i),
   dealer i.inventoryInterest,
   dealer i.marginInterest,
   dealer i.securedFinancingInterest,
   -- (a)(2) Rents.
   includeItem (exemptRent b) (rentsNet b),
   test (2*rentsNet b ≥ grossAdjusted b) "At least half of adjusted ordinary gross income.",
   [clause valid False (.rationalDollars (distributed b) 5)],
   money (paidNow d),
   [clause valid False (.rationalDollars (phcFollowingFifths d b.net545BeforeDividends) 5)],
   money (allConsents d),
   [clause valid False (.rationalDollars (10*forRentTest b - ordinary b) 10)],
   -- (a)(3) Mineral, oil and gas royalties.
   includeItem (exemptMineral b) (mineral b),
   test (2*mineral b ≥ grossAdjusted b) "At least half of adjusted ordinary gross income.",
   test (10*forMineralTest b ≤ ordinary b) "Other income including rents and copyright royalties at most ten percent.",
   money (tradeCosts b.costs162),
   money b.costs162.shareholderPersonalServiceCompensation,
   money b.costs162.specificallyDeductibleElsewhere,
   test (100*tradeCosts b.costs162 ≥ 15*grossAdjusted b) "Qualifying expenses at least fifteen percent.",
   -- (a)(4) Copyrights.
   includeItem (exemptCopyright b) (copyrights b),
   test (2*(copyrights b-r.fromAnyShareholderCreation) ≥ ordinary b) "At least half, excluding works created by shareholders.",
   money (forCopyrightTest b),
   money r.fromCreatorsOwningOverTenPercent,
   money r.dividendFromOtherwiseQualifiedHalfVoteHalfValueIssuer,
   money (rentsNet b + mineral b),
   test (10*forCopyrightTest b ≤ ordinary b) "Other recomputed amount within ten percent.",
   money (qualifyingCopyrightCosts r),
   money r.allocableTradeCosts.shareholderPersonalServiceCompensation,
   money r.paymentsIncludedInTradeCosts,
   money r.allocableTradeCosts.specificallyDeductibleElsewhere,
   test (4*qualifyingCopyrightCosts r ≥ adjustedCopyrightBase b) "At least a quarter of adjusted cost-test base.",
   money (copyrights b),
   -- (a)(5)–(8) Produced films, shareholder use, services and subchapter J.
   includeItem (2*producedRents b.film ≥ ordinary b) (producedRents b.film),
   money (producedRents b.film),
   [clause (valid ∧ voting) (¬userProperty b) (.dollars (userIncome b))],
   test (10*userOtherIncome b > ordinary b) "Recomputed amount exceeds ten percent.",
   money (userOtherIncome b),
   test true "Disregard shareholder use and rent in this threshold.",
   money b.intangibleUnder543a6Cii,
   money (copyrights b + mineral b),
   money (namedAmounts b Performer.serviceReceipts),
   money (namedAmounts b Performer.dispositionReceipts),
   test (b.performers.any qualifyingService) "Named or designable performer owns at least one quarter in value.",
   money b.estatesAndTrustsJ,
   -- (b)(1)–(2) Gross income and disjoint adjustment ceilings.
   test true "Use adjusted ordinary gross income under this part.",
   money (ordinary b),
   money b.capitalDispositionGains,
   money b.other1231bGains,
   money (grossAdjusted b),
   money (rentRemoval b),
   money (rental b rentalDepreciation),
   money (rental b PropertyReceipts.propertyTax),
   money (rental b PropertyReceipts.interest),
   money (rental b PropertyReceipts.rent),
   money (rentRemoval b),
   money (royaltyRemoval b),
   mineralItems (fun p => p.depreciationAndAmortization+p.depletion),
   mineralItems (fun p => p.propertyTax+p.severanceTax),
   mineralItems PropertyReceipts.interest,
   mineralItems PropertyReceipts.rent,
   mineralItems (fun p => min p.gross (mineralCosts p)),
   money (removedInterest i),
   money i.primaryMarketDealerTreasuryInterest,
   money i.condemnationJudgmentAndTaxRefundInterest,
   money (manufactureRemoval b),
   -- (b)(3)–(4), (c).
   money (rentsNet b),
   money (userIncome b),
   money (copyrights b),
   money (producedRents b.film),
   money b.manufacturedTangibleSameTypeSubstantial.gross,
   [clause (valid ∧ exemptSoftware b) False (.dollars b.software.licenseRoyalties)],
   money (mineral b),
   [clause (valid ∧ b.insurance.isSome) False (.signedDollars (grossIncome b))]]

inductive CharacterQuestion where
  | character543 (book : CharacterBook)
  deriving Repr, FromJson, ToJson
def incomeCharacterPlan : CharacterQuestion → Plan Effect
  | .character543 b => ⟨"US:543", holdingRows b ++
      softwareRows b.software (ordinary b) b.dividends b.net545BeforeDividends (acceptableBook b)⟩

abbrev holdingCharacterRule := readPlan incomeCharacterPlan
theorem holdingCharacter_cases (k : String) (q : CharacterQuestion) (v : Judgments Effect) :
    resolve (holdingCharacterRule k) q = some v ↔ permits (holdingCharacterRule k) q v :=
  prescribed_effect _ _ _

def characterExample (day : Nat) : CharacterBook :=
  {gross := 320000, software := {softwareFirm with licenseRoyalties := 0},
   regularRents := {gross := 180000, propertyTax := 40000},
   investment := {ordinaryInterest := 62000}, dividends := electedAfterClose day,
   net545BeforeDividends := 72016, disjointCategoriesAndCrossComputationsVerified := true}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem category_recomputation_agrees :
    let a := characterExample 15
    let b := characterExample 16
    acceptableBook a ∧ acceptableBook b ∧ grossAdjusted a = grossAdjusted b ∧
    holdingIncome a = 62000 ∧ holdingIncome b = 202000 ∧
    (calculateCompany (rentCompany 15 true)).map AnnualTax.countedAsHolding = some (holdingIncome a) ∧
    (calculateCompany (rentCompany 16 true)).map AnnualTax.countedAsHolding = some (holdingIncome b) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
