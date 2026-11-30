import TaxLaw.ForeignOilCarry

namespace TaxLaw.CorporateEarningsLaw

def oilLimitationRows (x : OilYear) : List Finding :=
  let r := useOilCredits x
  let q := x.oneCategoryBefore907
  let ok := r.isSome
  let a := x.lines.filter extracting
  let b := x.lines.filter (fun p => !extracting p)
  let tax := oilTaxes x.lines
  let v := fun (f : OilCredits → Nat) => optionalAmount (r.map f)
  let kind := fun k => balanceIf ok (oilProfit (x.lines.filter (fun e => e.kind == k)))
  let channel := fun k => balanceIf ok (oilProfit (x.lines.filter (fun e => e.channel == k)))
  let d := amountIf ok
  let money := balanceIf ok
  let say := instructionIf ok
  let old := legacyExtraction x
  let new := newerExtraction x
  let total := oilProfit x.lines
  let pricing := (x.lines.map (·.fairMarketPriceCorrection)).sum
  [v (fun t => min t.oilCeiling tax) ++
     reviewIf (!ok) "Verify adjusted foreign amounts, applicable limitation, vintages, category and available prior-year capacity.",
   d (oilIncome907 x),v (·.oilCeiling),ratioIf (ok && x.company) 21 100,
   ratioIf (ok && !x.company) q.preCreditTax q.globalTaxable,
   say "Combine extraction and related activities.",money total,money (oilProfit a),money (oilProfit b),
   d tax,d (oilTaxes a),d (oilTaxes b),say "Exclude U.S. and possession sources.",
   money (oilProfit a),kind .extraction,kind .extractionEquipment,say "Exclude passive dividends and interest.",
   money (oilProfit b),kind .refining,kind .carriage,kind .sale,kind .usedAssets,kind .relatedService,
   say "Exclude passive dividends and interest.",say "Trace indirect receipts to operating sources.",
   channel .interest904,channel .deemed960,channel .partnership,say "Include only attributable amounts.",
   d (oilIncome907 x),d old,d new,d (old+new) ++ say "Recharacterized items stay foreign but cease to be oil or gas income.",
   d old,money (oilProfit a),d (x.losses1983Through2008-x.legacyRecharacterized),d x.losses1983Through2008,
   d x.legacyRecharacterized,d new,money (total-old),
   d (x.combinedLossesSince2009-x.combinedRecharacterized),d x.combinedLossesSince2009,d x.combinedRecharacterized,
   d ((-total).toNat-x.exclusionsFromCurrentLoss),money (((x.lines.map (·.gross)).sum:Int)+pricing),
   d (x.lines.map (·.deductions)).sum,say "Omit §172 deduction for loss calculation.",
   d x.exclusionsFromCurrentLoss,say "Exclude historical foreign expropriation losses.",
   say "Exclude casualty and theft losses.",say "Exclude only uncompensated loss.",
   say "Measure older extraction losses under pre-2008 rules.",d (oilTaxes a),
   money pricing ++ say "Substitute market value for posted prices on covered sales and nongovernmental purchases.",
   say "Subsection (e) repealed.",
   v (·.backOil) ++ v (fun t => (t.nextOldestFirst.map Prod.fst).sum) ++
     say "Credit only. First back one year, then forward ten.",
   v (·.oldOil),v (fun t => t.oilCeiling-tax),d tax,v (·.oldOil),v (fun t => t.overallCeiling-t.usedCurrent),
   d q.otherwiseAvailableNow,v (·.oldOrdinary),v (·.oldOil),
   v (·.backOrdinary) ++ say "Use §907 before §904 for the same originating year.",
   v (fun t => t.usedCurrent+t.oldOrdinary+t.oldOil),
   say "Historic pre-2009 unused credit transition.",say "Historic 2009 carryback transition."]
end TaxLaw.CorporateEarningsLaw
