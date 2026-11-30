import TaxLaw.SavingsReserveHistory

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def historicalThriftRule (name : String) : Finding :=
  [CodeConstructionLaw.clause True True (.instruction name)]
def thriftDistributionRows (x : ThriftEvent) : List Finding :=
  let h := x.history
  let ok := reserveHistoryOK h
  let p := reservePayout x
  let r := chargeThrift x
  let n := fun f => optionalAmount (r.map f)
  let note := fun t => instructionIf (ok && t)
  let out := h.firstYearOutside581.isSome
  let legacy := protectedThrift h
  let floor := adjustedOpening1996 h
  let small := ok && h.smallBank1996
  let disqualify := small && h.disqualificationYearOpeningReserve.isSome
  let why := "§593(f) ended these rules for years beginning after 1995."
  -- (a) through (d) cannot authorize any 2025 addition.
  List.replicate 38 (historicalThriftRule why) ++
  [amountIf r.isSome x.amount ++
     reviewIf (!ok || (!reserveEventExcluded x && p.baseReserve+p.supplemental > 0 && r.isNone) ||
       (out && x.amount > 0)) "Check remaining reserves, timing of bank exit and tax on the gross charge.",
   n ChargedAccounts.outOfEarnings,
   n ChargedAccounts.baseCharged,
   n ChargedAccounts.supplementalCharged,
   n ChargedAccounts.fromOtherAccounts,
   note (r.isSome && x.redemptionOrLiquidation) "Draw both reserves before E&P on redemption or liquidation." ++
     note (x.transaction381 || x.agencyRedemptionOfAssistanceInterest || x.qualifyingDistributionOfAllBankStock) "Distribution excluded from §593(e).",
   n ChargedAccounts.includedInGross ++ n ChargedAccounts.attributableTax ++ n ChargedAccounts.shareholderFromReserves,
   amountIf ok 0 ++ note true "No current addition under §593 to qualifying real property reserves.",
   historicalThriftRule why,
   instructionIf true why,
   note true "Transition from the pre-1996 method.",
   note true "Change of accounting method.",
   note true "Deem initiation and consent.",
   amountIf ok (h.reserve1995-floor),
   amountIf ok (h.reserve1995-floor),
   amountIf ok 0 ++ note true "The original six counted years have elapsed.",
   amountIf ok (h.reserve1995-floor),
   amountIf ok h.reserve1995,
   amountIf ok legacy,
   amountIf ok h.reserve1987,
   amountIf ok legacy,
   note h.smallBank1996 "Initially a small bank.",
   amountIf small h.balanceUnderExperienceMethod,
   amountIf small floor,
   amountIf small legacy ++ note h.smallBank1996 "Distributions, later disqualification and §381 retain the protected amount without the small-bank floor.",
   amountIf (ok && out) (currentExitIncome h)] ++
  List.replicate 9 (historicalThriftRule "The 1996–97 residential lending suspension window has closed.") ++
  [note disqualify "Later large-bank disqualification.",
   amountIf disqualify (h.disqualificationYearOpeningReserve.getD 0-legacy),
   note disqualify "Alternative §585(c)(4) cut-off method.",
   amountIf disqualify (h.disqualificationYearOpeningReserve.getD 0-legacy),
   amountIf disqualify 0,
   amountIf (ok && x.transaction381 && !out) (remainingThrift h+h.supplementalLeft),
   note h.convertedToExemptCreditUnion "Exempt credit union.",
   amountIf (ok && h.convertedToExemptCreditUnion) (currentExitIncome h),
   note h.convertedToExemptCreditUnion "Treat as leaving bank status.",
   note true "Trace protected reserves through each reorganization."]
end TaxLaw.CorporateEarningsLaw
