import TaxLaw.RestrictedTaxPeriods

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open International (Potential901 Levy)

inductive Claimant901 where
  | citizen | domesticCorporation | residentAlien | alienPuertoRico | estateOrTrust | foreign906
  deriving Repr, DecidableEq, ToJson, FromJson
structure ForeignLevy where
  claimant : Claimant901
  electionWithinRefundPeriod : Bool
  classification : Levy
  paidToPossession : Bool := false
  residentEstateOrTrustShareEstablished : Bool := false
  takesSection906Only : Bool := false
  taxesAccounted : Nat
  throughPartnershipTrustEstate : Nat := 0
  deemed960 : Nat := 0
  proclamationAppliesToCitizenAndYear : Bool := false
  reciprocalCreditGranted : Bool := false
  discForeignDividend : Nat := 0
  mineralTax : Nat := 0
  taxOnMineralsWithDepletion : Nat := 0
  taxOnMineralsWithoutDepletion : Nat := 0
  nonmarketOilGasTradeTaxWithoutEconomicInterest : Nat := 0
  possessionsDistributionTaxWithDRD : Nat := 0
  additionalPossessionsDistributionTaxNonrecognition : Nat := 0
  taxReferenceSubsidy : Nat := 0
  otherDisallowedIncluding245Aand960d4 : Nat := 0
  countryPeriod : Option BarredPeriod := none
  grossWithholding : Option TaxAtSource := none
  acquisition : Option OverseasAcquisition := none
  competentCountryAndAmountsNoOverlap : Bool
  deriving Repr, ToJson, FromJson
def entitled901 (x : ForeignLevy) :=
  match x.claimant with
  | .citizen | .domesticCorporation => true
  | .residentAlien | .alienPuertoRico =>
      x.paidToPossession || !x.proclamationAppliesToCitizenAndYear || x.reciprocalCreditGranted
  | .foreign906 => x.takesSection906Only
  | .estateOrTrust => x.residentEstateOrTrustShareEstablished
def depletionDenied (x : ForeignLevy) :=
  min x.mineralTax x.taxOnMineralsWithoutDepletion - x.taxOnMineralsWithDepletion
def distributionDenied (x : ForeignLevy) :=
  x.possessionsDistributionTaxWithDRD+x.additionalPossessionsDistributionTaxNonrecognition
def potentialLevy (x : ForeignLevy) : Potential901 :=
  ⟨x.electionWithinRefundPeriod && entitled901 x,x.classification,x.countryPeriod.any closedToCredit,x.taxesAccounted,
    depletionDenied x + x.nonmarketOilGasTradeTaxWithoutEconomicInterest + distributionDenied x +
      x.taxReferenceSubsidy+x.otherDisallowedIncluding245Aand960d4,
    (x.acquisition.map acquisitionTaxDenied).getD 0,x.grossWithholding.bind withholding901⟩
def validLevy (x : ForeignLevy) :=
  let p := potentialLevy x
  x.competentCountryAndAmountsNoOverlap && x.throughPartnershipTrustEstate+x.deemed960 ≤ p.amount &&
    x.mineralTax ≤ p.amount && x.countryPeriod.all countryDatesReady &&
    x.acquisition.all (fun q => q.affectedForeignTax ≤ p.amount && coveredAcquisitionReady q) &&
    x.grossWithholding.all (fun w => regularWindow w.window && w.taxAttributableToRelatedPayments ≤ p.amount &&
      (!w.dividend || w.security)) &&
    p.concessionSubsidyOrOtherDisallowed+p.coveredAcquisitionDisqualified ≤ p.amount
def amountBefore904 (x : ForeignLevy) :=
  let p := potentialLevy x
  if validLevy x && p.eligibleTaxpayerTakesCredit then International.otherwiseCreditable p else 0
def allowance901Rows (x : ForeignLevy) : List Finding :=
  let p := potentialLevy x
  let ok := validLevy x
  let c := x.claimant
  let alien := c == .residentAlien || c == .alienPuertoRico
  let recip := ok && alien && !x.paidToPossession && x.proclamationAppliesToCitizenAndYear
  let eligible := p.eligibleTaxpayerTakesCredit
  let v := fun (on : Bool) => amountIf (ok && on) (amountBefore904 x)
  let ore := ok && x.mineralTax > 0
  let fuel := ok && x.nonmarketOilGasTradeTaxWithoutEconomicInterest > 0
  let island := ok && distributionDenied x > 0
  let subsidy := ok && x.taxReferenceSubsidy > 0
  let beforeHold := if ok && eligible then
    International.otherwiseCreditable {p with investmentHoldingTest := none} else 0
  [v true ++ instructionIf (ok && eligible) "Before §904 limits. Exclude §26(b) taxes and honor the refund-period election." ++
     reviewIf (!ok) "Confirm claimant, compulsory foreign levy, excluded amounts, attribution, holding and tax year.",
   amountIf ok x.deemed960,v (c == .citizen || c == .domesticCorporation),
   v (alien && x.paidToPossession),v (alien && !x.paidToPossession),v (c == .foreign906),
   amountIf (ok && eligible) x.throughPartnershipTrustEstate,
   instructionIf recip "Applicable presidential proclamation.",
   instructionIf (recip && !x.reciprocalCreditGranted) "No comparable resident credit.",
   instructionIf recip "Failure after U.S. request.",instructionIf recip "Public interest finding.",v recip,
   amountIf ok x.discForeignDividend,amountIf ore (depletionDenied x),
   amountIf ore (min x.mineralTax x.taxOnMineralsWithoutDepletion),amountIf ore x.taxOnMineralsWithDepletion,
   instructionIf ore "Mineral extraction, primary processing and product distribution, including covered dividends.",
   amountIf fuel x.nonmarketOilGasTradeTaxWithoutEconomicInterest,
   instructionIf fuel "No depletable economic interest.",instructionIf fuel "Nonmarket purchase or sale price.",
   amountIf island (distributionDenied x),instructionIf island "Attributable to possession-corporation periods.",
   amountIf island x.possessionsDistributionTaxWithDRD,amountIf island x.additionalPossessionsDistributionTaxNonrecognition,
   instructionIf island "Deny both the credit and the deduction.",
   instructionIf island "Trace historical §936, §931 or §957(c) periods.",
   instructionIf true "Former subsection (h) repealed.",amountIf subsidy x.taxReferenceSubsidy,
   instructionIf subsidy "Subsidy to taxpayer, related party or transaction party.",
   instructionIf subsidy "Subsidy measured by tax or its base."] ++
  restrictedRows x.countryPeriod x.taxesAccounted ++ foreignHoldingRows x.grossWithholding beforeHold ++
  coveredAcquisitionRows x.acquisition ++
  [instructionIf ok "Review the deduction under §§164 and 275.",
   instructionIf (ok && x.throughPartnershipTrustEstate > 0) "Partners elect individually under §703(b).",
   instructionIf (ok && c == .estateOrTrust) "Use §642(a).",
   instructionIf ok "Check reporting failure reductions under §6038."]

def replacementTaxRows (x : ForeignLevy) : List Finding :=
  [amountIf (validLevy x && x.classification == .qualifiedInLieuOfGenerallyImposed) (amountBefore904 x) ++
    instructionIf (x.classification == .qualifiedInLieuOfGenerallyImposed)
      "Treat qualifying substitute levies as foreign income taxes for this part and §§164 and 275."]
def overseasLevy (covered : Bool) : ForeignLevy :=
  {claimant := .domesticCorporation,electionWithinRefundPeriod := true,classification := .admissibleIncomeWarOrExcessProfits,
   taxesAccounted := 20000,acquisition := if covered then some basisPurchase else none,
   competentCountryAndAmountsNoOverlap := true}
def substituteLevy := {overseasLevy false with classification := .qualifiedInLieuOfGenerallyImposed}
theorem new_basis_reduces_prelimit_credit :
    amountBefore904 (overseasLevy true) = 15000 ∧ amountBefore904 substituteLevy = 20000 ∧
    amountBefore904 {substituteLevy with countryPeriod := some (hypotheticalDesignation 15)} = 0 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
