import TaxLaw.ForeignDistributionOrder

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def investmentFindings (x : DistributionCycle) : List Finding :=
  let i := x.investment
  let r := distributeBeforeInvestment x
  let ok := r.isSome && !x.betweenCFCs
  let old := x.firstBefore1996ExcessPassive-((r.map (·.formerPassivePaid)).getD 0)
  let first := ((r.map (·.remainingAfterCash.first)).getD 0)-old
  let lost := ok && ceasesBeforeYearEnd i
  let q := shareholderQuarters i
  let assets := (retainedClosings i).flatMap (·.assets)
  let n := amountIf ok
  let count := fun (f : DomesticInvestment → Bool) => countIf ok (assets.filter f).length
  let total := fun (f : DomesticInvestment → Bool) =>
    shareIf ok ((assets.filter f).map domesticValue).sum q.length
  let kind := fun k => total (·.kind == k)
  let exc := fun (p : InvestmentException → Bool) =>
    let applies := assets.filter (fun a => p a.exception && !overridesExceptions a && statutoryProperty a)
    shareIf ok (applies.map detachedValue).sum q.length
  [optionalAmount (r.map (·.tentativeProperty)) ++ optionalAmount (r.map (·.hypotheticalDeduction)) ++
     optionalAmount (r.map (·.actual.propertyAmount)) ++ reviewIf r.isNone "Verify §245A, quarter ends, E&P, acquisition dates and security terms.",
   n (DRD.ratio 1 q.length q.sum-first),
   shareIf ok q.sum q.length,
   n first,n (International.weight (applicable956 i) i.ownershipShare),
   shareIf ok (assets.map (fun a => a.basisForEarnings-a.liability)).sum q.length,
   n (applicable956 i), n i.earningsPriorPositive,balanceIf ok (current956 i),
   n (i.distributionsForYear+i.firstCategoryAfterDistributions),
   n i.applicableEarningsBeforeControl,
   dateIf lost i.lastCFCDate, fractionFinding lost i.ownershipShare,
   countIf lost q.length,ratioIf lost i.daysControlled i.yearDays,
   total statutoryProperty,kind .tangible,kind .stock,kind .obligation,
   total coveredRight,kind .patentCopyright,kind .invention,kind .secretProcess,kind .similarRight,
   count (fun a => coveredRight a && a.rightsAcquiredOrDevelopedForUS),
   exc (fun _ => true),exc (fun e => e matches .governmentCash | .bankDeposit | .holdingDeposit ..),
   exc (fun e => e matches .bankDeposit),exc (fun e => e matches .holdingDeposit ..),
   exc (fun e => e matches .acquiredForExport),exc (fun e => e matches .tradeCredit ..),
   exc (fun e => e matches .overseasTransport),exc (fun e => e matches .insuranceReserves ..),
   exc (fun e => e matches .outsideDomesticIssuer ..),exc (fun e => e matches .movableResourceEquipment),
   n i.pastTaxedECI,
   exc (fun e => e matches .qualifyingDealerMargin ..),exc (fun e => e matches .liquidDealerCollateral ..),
   exc (fun e => e matches .dealerSecurity ..),
   count (fun a => a.exception matches .dealerSecurity true _),
   count (fun a => a.exception matches .dealerSecurity _ true),
   exc (fun e => e matches .noncorporateDebt ..),
   count (fun a => a.exception matches .noncorporateDebt ..),
   count (fun a => a.exception matches .noncorporateDebt false false),
   count (fun a => a.exception matches .noncorporateDebt true _),
   count (fun a => a.exception matches .noncorporateDebt _ true),
   instructionIf ok "Apply §475 dealer definitions, including futures commission merchants.",
   total overridesExceptions,count (·.tradeOrServiceReceivableFromRelatedUS),count (·.obligatedUSPerson),
   instructionIf (ok && assets.any overridesExceptions) "Apply §864(d) terms and preserve only the taxed-ECI exception.",
   kind .pledgeOrGuarantee,
   instructionIf ok "Confirm regulatory valuation and anti-abuse rules, including indirect funding."]
end TaxLaw.CorporateEarningsLaw
