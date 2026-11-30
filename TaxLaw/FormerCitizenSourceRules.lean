import TaxLaw.SuspendedFormerCitizenPeriods

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def formerSourceRows (x : FormerCitizenGain) : List Finding :=
  let a := alternativeOnFormerGain x
  let d := International.expatriation x.test.how
  let y := (d.map (·.year)).getD 0
  let ok := a.isSome
  let old := ok && d.any historicalCutoff
  let covered := a.any (·.withinExtendedYear)
  let tax := a.bind (·.alternativeTax)
  let gain := (a.map (·.supplementalUSGain)).getD 0
  let former := expiredNationality x
  let note := fun b => instructionIf (old && b)
  let funds := fun b => amountIf (tax.isSome && b) gain
  let foreign := x.property == .foreignCompanyShares
  let p := x.maxForeignOwnershipInEarlierTwoYears
  let exchanged := covered && x.wouldDeferGain
  let contributor := covered && x.basisTraceContributionBeforeOriginalExpiry
  let employment := employmentRelief x
  let country := x.timelyNewHomeBirthCountry
  [optionalAmount tax ++ reviewIf (!ok) "Verify dates, risk suspension and both tax computations.",
   note (d.any (reachedByLegacy x)) "A historical §877(a)(2) test applies.",
   shareIf ok x.test.netTaxPrecedingFive.sum 5,
   balanceIf ok x.test.netWorth,
   instructionIf (!x.test.certifiedComplianceAndEvidence) "Certification test triggers coverage.",
   amountIf ok (formerThreshold y),
   amountIf tax.isSome x.computed877BeforeForeignReduction,
   funds true ++ note covered "Begin with §872(a).",
   note covered "Allow connected deductions with appropriate apportionments.",
   amountIf tax.isSome (min (x.computed877BeforeForeignReduction-x.baseline871) x.taxOnAdditionalForeignIncome) ++
    note covered "Preserve §873(b) and corresponding profit-transaction loss deductions.",
   note (oldLossException x) "Two financial tests excluded.",
   note (oldLossException x && x.bornDualStillCitizen) "Dual citizen exception.",
   note x.bornDualStillCitizen "Other birth citizenship continues.",
   note (x.neverResident && x.neverHeldUSPassport && x.eachPriorTenCalendarYearsAtMost30Days) "No substantial contacts.",
   note x.bornDualStillCitizen "Apply all three contact tests.",
   note x.neverResident "No U.S. tax residence.",
   note x.neverHeldUSPassport "No U.S. passport.",
   note x.eachPriorTenCalendarYearsAtMost30Days "At most thirty days each preceding year.",
   note (oldLossException x && x.neitherParentUSCitizen && x.test.before18Years6Months) "Minor exception.",
   note x.bornUSCitizen "U.S. citizen by birth.",
   note x.neitherParentUSCitizen "Neither parent a citizen at birth.",
   note x.test.before18Years6Months "Relinquishment before eighteen and a half.",
   note x.eachPriorTenCalendarYearsAtMost30Days "Annual presence within limits.",
   -- Deemed U.S. source and changes of source.
   funds true,funds (!x.wouldDeferGain),funds (x.property == .usLocatedNonsecurity),
   funds (x.property == .domesticIssuerOrDebtor),funds foreign,
   note (foreign && powerSize p > 5000) "Strict majority within two preceding years.",
   ratioIf (covered && foreign) p.voteBP 10000,ratioIf (covered && foreign) p.valueBP 10000,
   amountIf (covered && foreign) x.correspondingEarningsBeforeLoss,
   funds exchanged,dateIf exchanged x.singleGainOrExchangeDate,
   note exchanged "Gain otherwise deferred.",
   note (exchanged && x.fromUSToForeignSource) "Prior U.S. source.",
   note (exchanged && x.fromUSToForeignSource) "New property yields foreign source.",
   note (exchanged && x.validContinuingSourceAgreement) "Continue U.S. source. Recognize deferred gain on transferee disposition.",
   note exchanged "Test the regulated five-year lookback.",
   note x.removalOrOtherRegulatedExchange "Apply deemed exchange rules.",
   note (x.removalOrOtherRegulatedExchange && x.domesticTangibleRemoval) "Appreciated tangible property removed.",
   note (x.removalOrOtherRegulatedExchange && !x.domesticTangibleRemoval) "Other change of source.",
   funds (exchanged && x.removalOrOtherRegulatedExchange),
   countIf old ((a.map (·.suspendedDays)).getD 0),
   note (x.diminishedRisk.any (·.reason == .option)) "Suspend for protective put.",
   note (x.diminishedRisk.any (·.reason == .specialStock)) "Suspend for another party's right to purchase.",
   note (x.diminishedRisk.any (fun r => r.reason == .shortSale || r.reason == .otherDevice)) "Suspend for short sale or other diminished risk.",
   -- Contributed property and residence.
   funds contributor,
   note contributor "Transfer before original deadline.",
   note contributor "Property with U.S.-source income.",
   funds (contributor && x.wouldControlAsUSShareholder),
   note contributor "Check deemed U.S. ownership.",
   note x.wouldControlAsUSShareholder "CFC if still a U.S. person.",
   note x.wouldControlAsUSShareholder "Would be a U.S. shareholder.",
   ratioIf contributor x.propertyDeemedSoldFraction.owned x.propertyDeemedSoldFraction.total,
   note contributor "Apply anti-avoidance regulations.",
   note contributor "Test a sale to the corporation.",
   note contributor "Trace substitute property.",
   note contributor "Report the contribution.",
   optionalDate (if !former then d else none),
   instructionIf (!former && d.isSome) "At least eight counted permanent-resident years out of fifteen.",
   note (!former) "No citizenship exceptions.",
   amountIf (old && !former) (International.exitBasis x.lot),
   note (!former && x.regulatedResidentClassException) "Excluded regulatory category.",
   note (!former) "Check long-term resident regulations.",
   note covered "Proof burden shifts on the Secretary's specified showing.",
   countIf covered (remainingDays877 x) ++ note (a.any (·.treatAsResident)) "Apply citizen or resident treatment.",
   countIf (covered && employment) x.employmentDays,
   note x.employerRelated "Disqualified related employer.",
   note x.employerNotPermitted "Employer requirements unmet.",
   countIf (covered && employment) (min 30 x.employmentDays),
   note (country != .none && x.fullyTaxableThere) "Birth country and full tax liability.",
   note (country != .none) "Citizen or resident there within a reasonable time.",
   note (country == .own) "Individual's birthplace.",
   note (country == .spouse) "Spouse's birthplace.",
   note (country == .parent) "Parent's birthplace.",
   note x.fullyTaxableThere "Fully liable there.",
   note x.atMost30InEachOfTenYearsEndingAtLoss "Short annual presence in each prior year.",
   instructionIf (d.any (fun v => v.stamp ≥ 20080617)) "Apply §877A and the incorporated §877(a)(2) and (e)(2) tests."]
end TaxLaw.CorporateEarningsLaw
