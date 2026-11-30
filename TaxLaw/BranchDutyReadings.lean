import TaxLaw.BranchAndFranchiseReturns

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def branchIncomeRows (x : BranchAccounts) : List Finding :=
  let ok := x.foreignCorporation && !x.internationalOrganization && branchBooksValid x
  let e := branchBasis884 x
  let b := International.branchTaxes e
  let gain := 0 < b.increaseInEquity
  let release := b.increaseInEquity < 0
  let assets := ((originAmounts x .ordinaryECI).map (·.closingAssets)).sum
  let debt := ((originAmounts x .ordinaryECI).map (·.closingLiabilities)).sum
  let dropped := x.books.filter (·.origin != .ordinaryECI)
  let exclude := fun origin => balanceIf ok (currentECEP x origin)
  let p := x.residence
  let treaty := ok && e.qualifiedResidentAndIncomeTreaty
  let div := ok && x.foreignCorporateRecipient.isSome && x.dividend861a2BFromThisYear > 0
  let pay := ok && x.usBusinessOrDeemedECI
  let note := fun cond => instructionIf (ok && cond)
  [centsIf ok b.profitsTaxCents ++ reviewIf (branchDue x).isNone "Confirm ECEP, regulations and any treaty rates.",
   amountIf ok b.dividendEquivalent,
   balanceIf (ok && gain) b.increaseInEquity,
   balanceIf (ok && gain) e.netEquityAtEnd,
   balanceIf (ok && gain) e.netEquityAtStart,
   amountIf (ok && gain) e.currentEligibleEarnings.toNat ++ amountIf (ok && gain) b.dividendEquivalent,
   balanceIf (ok && release) (-b.increaseInEquity),
   balanceIf (ok && release) e.netEquityAtStart,
   balanceIf (ok && release) e.netEquityAtEnd,
   amountIf (ok && release) (min b.priorPool (-b.increaseInEquity).toNat),
   amountIf (ok && release) b.priorPool,
   amountIf ok b.priorPool,
   balanceIf ok (x.past.map (·.ecep)).sum,
   amountIf ok (x.past.map (·.dividendEquivalent)).sum,
   balanceIf ok e.netEquityAtStart,
   balanceIf ok e.netEquityAtEnd,
   amountIf ok assets,
   amountIf ok debt,
   countIf ok (originAmounts x .ordinaryECI).length,
   amountIf ok assets ++ note true "U.S. money and earnings-and-profits adjusted asset bases.",
   amountIf ok debt,
   note true "Reconcile with §882(c)(1) deduction allocations.",
   balanceIf ok (x.books.map (·.earningsBeforeDistributions)).sum,
   balanceIf ok e.currentEligibleEarnings,
   balanceIf ok (dropped.map (·.earningsBeforeDistributions)).sum,
   exclude .exemptTraffic883, exclude .oldFSC, exclude .realtyStock897, exclude .relatedInsurance, exclude .election882e,
   balanceIf ok (branchEquity dropped true) ++ balanceIf ok (branchEquity dropped false),
   note (!treaty) "Apply the ordinary branch profits rate.",
   note p.incomeTreatyAndResident "Resident of an income treaty country.",
   note (eligibleBranchTreaty p) "Treaty residence requirements satisfied for these items.",
   note treaty "Apply §§1.884-1(g) and 1.884-5, including limits on earlier accumulated earnings.",
   ratioIf treaty e.branchRateBP 10000,
   ratioIf (treaty && x.branchProfitRateBP.isSome) e.branchRateBP 10000,
   ratioIf (treaty && x.branchProfitRateBP.isNone) x.whollyOwnedDividendRateBP 10000,
   note treaty "Observe any other treaty limits.",
   note x.subjectToBranchTaxAfterTreaty "Exclude dividends from this year's E&P under §§871(a), 881(a), 1441 and 1442.",
   amountIf div x.dividend861a2BFromThisYear,
   amountIf div x.dividend861a2BFromThisYear,
   note (div && !x.subjectToBranchTaxAfterTreaty) "Second-tier exemption unavailable.",
   note (div && !x.subjectToBranchTaxAfterTreaty) "Apply separate payer and recipient treaty tests.",
   note (p.lobEffectiveOrAmendedAfter1986 && treaty) "Post-1986 limitation-on-benefits route.",
   note (branchOwnershipRoute p) "Ownership and base-erosion route.",
   ratioIf (ok && p.disqualifyingValueBP ≥ 5000) p.disqualifyingValueBP 10000,
   ratioIf (ok && p.disqualifyingPaymentsBP ≥ 5000) p.disqualifyingPaymentsBP 10000,
   note (publicBranchRoute p) "Public-company route.",
   note p.tradedHome "Own stock primarily and regularly traded at home.",
   note p.ownedEntirelyByTradedHomeCompany "Wholly owned by public corporation organized there.",
   note (p.ownedEntirelyByDomesticCompany && p.domesticParentPublicUS) "Domestic parent route.",
   note p.ownedEntirelyByDomesticCompany "Wholly owned by domestic corporation.",
   note p.domesticParentPublicUS "Domestic parent primarily and regularly traded in the United States.",
   note p.ruling "Discretionary qualified-resident ruling." ++
     note p.activeBusinessTestForAllRelevantIncome "Active-business rule applies for these items.",
   instructionIf x.internationalOrganization "International organization outside §884.",
   note pay "U.S. business or deemed ECI.",
   amountIf pay x.domesticDeemedBranchInterest,
   amountIf pay b.excessInterest ++ centsIf pay b.excessTaxCents,
   amountIf pay x.interestExcludedByRegulation,
   amountIf pay x.allocableInterest,
   note (pay && branchRelief x) "Payer entitled to treaty interest rate.",
   note (pay && p.incomeTreatyAndResident) "Treaty with payer country.",
   note (pay && eligibleBranchTreaty p) "Payer meets residence conditions.",
   note (pay && x.foreignCorporateRecipient.isSome) "Apply recipient treaty separately.",
   note (pay && x.foreignCorporateRecipient.any (·.incomeTreatyAndResident)) "Treaty with recipient country.",
   note (pay && x.foreignCorporateRecipient.any eligibleBranchTreaty) "Recipient meets residence conditions.",
   note true "Apply distribution and controlled-corporation transfer adjustments."]
end TaxLaw.CorporateEarningsLaw
