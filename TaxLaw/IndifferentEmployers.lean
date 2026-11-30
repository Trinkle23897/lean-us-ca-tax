import TaxLaw.AssetsUnderSection409
import TaxLaw.ForeignPayWithoutForfeiture

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw

def forfeitureAndForeignEntities (q : PayTerms) : List Finding :=
  let state := assess457A true q
  let result := assess457A false q
  let sponsor := q.serviceRecipient
  let gain := q.gainRecognitionRule
  let corp := sponsor.corporationRatherThanPartnership
  let nongov := nonqualifiedEntity sponsor == some true
  let allocated := ratioIf (sponsor.grossIncomeUnderApplicableNotice > 0)
    sponsor.nonTreatyExemptECIOrAllocationToEligiblePersons sponsor.grossIncomeUnderApplicableNotice
  let year := match result with | some (.include y _) | some (.includeLate y ..) => some y | _ => none
  let add := match result with | some (.includeLate _ _ _ k) => some k | _ => none
  let late := add.isSome
  let timely := q.paid.any (fun d => d.stamp ≤ (lastOfTwelve q).stamp)
  let rules := instructionIf nongov
  [amountIf year.isSome q.compensationDollars ++ instructionIf (state == some .outside) "California omits §457A." ++ reviewIf result.isNone "Check nonqualified entity, dates, valuation and premium interest.",
   rules "Nonqualified service recipient.",
   instructionIf (corp && nongov) "Foreign corporation outside either exemption.",
   allocated,
   instructionIf (corp && sponsor.corporationMeetsComprehensiveTaxTest) "Comprehensive tax exemption.",
   allocated ++ instructionIf (!corp && nongov) "Partnership fails eligible allocation threshold.",
   instructionIf (!corp) "Exclude foreign persons without comprehensive taxation.",
   instructionIf (!corp) "Exclude exempt organizations.",
   instructionIf (result == some .awaitAmount) "Wait until determinable.",
   countIf year.isSome (year.getD 0),
   centsIf late (add.getD 0),
   centsIf late (q.premiumInterestCents.getD 0),
   centsIf late (20*q.compensationDollars),
   countIf late (firstYear q) ++ instructionIf late "Add one point to §6621 underpayment rate.",
   rules "Apply special forfeiture and timing definitions.",
   dateIf nongov q.forfeitureRiskEnds ++ rules "Require future substantial services except qualifying investment gain.",
   instructionIf (untilSale gain) "Under authorizing regulations retain forfeiture risk until gain disposition.",
   instructionIf gain.singleAssetNotFund "Single nonfund investment.",
   instructionIf gain.acquiredDirectlyByFund "Direct acquisition by fund.",
   instructionIf gain.activeManagementByFundOrRelated "Active management defeats exception.",
   instructionIf gain.substantiallyAllOtherGainAllocatedToInvestors "Allocate substantially all remaining gain to investors.",
   instructionIf (untilSale gain) "Twelve-month exclusion unavailable.",
   instructionIf true "Either foreign tax route may establish comprehensive coverage.",
   instructionIf true "Eligibility for comprehensive treaty benefits.",
   instructionIf true "Alternatively demonstrate comprehensive tax to Secretary.",
   instructionIf q.deferredPlan409AdOrLinkedEquityAppreciation "Include §409A(d) or equity appreciation rights.",
   dateIf (timely && !untilSale gain) (lastOfTwelve q) ++ instructionIf (timely && !untilSale gain) "Paid within twelve months after recipient year of vesting.",
   instructionIf (corp && q.deductibleInCashAgainst882AtLapse) "Cash deduction against taxable §882 income exempts the amount.",
   rules "Include deferred earnings and apply controlled group rules.",
   rules "Regulations may disregard forfeiture risk."]

theorem delayed_gain_comparison :
    assess457A false (overseasPay (some 2025)) = some (.includeLate 2025 20000 2023 423750) ∧
    assess457A true (overseasPay (some 2025)) = some .outside := by decide +kernel
end TaxLaw.CorporateEarningsLaw
