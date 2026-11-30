import TaxLaw.ForeignSellingAndServices

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def foreignBaseFindings (x : CompanyBaseSchedule) : List Finding :=
  let ok := baseScheduleValid x
  let xs := groupItems954 x
  let b := bases954 xs
  let byNature := fun (p : Overseas.ForeignBase → Bool) =>
    amountIf ok ((xs.filter (fun s => p s.item.nature && regularFBC s)).map (netFBC b)).sum
  let n := amountIf ok
  [n (earnedFBC xs-earnedInsurance xs) ++ reviewIf (!ok) "Verify transaction classifications, grouping, expense priorities and foreign unit rates.",
   byNature (fun p => p matches .passive ..),byNature (fun p => p matches .buySell ..),byNature (fun p => p matches .services ..),
   instructionIf ok "Former paragraph repealed.",instructionIf ok "Former paragraph repealed.",
   ratioIf ok b.regular b.allGross,n b.regular,shareIf ok b.allGross 20,n 1000000,
   amountIf (ok && b.test == .deMinimis) (earnedFBC xs),
   amountIf (ok && b.test == .full) (earnedFBC xs) ++
     instructionIf (ok && b.test == .full && !b.includeOrdinary) "For gross underlying high-tax exclusions above 90%, omit additional income.",
   n (totalsFBC (xs.filter (fun v => regularFBC v && (v.item.nature matches .insuranceSubject)))),
   n b.highTaxUnderlying ++ ratioIf ok 189 1000,
   amountIf ok x.assignedToPassive ++ n x.focal.expensesIncludingInterest]
def holdingCompanyFindings (x : CompanyBaseSchedule) : List Finding :=
  let f := x.focal
  let p := passiveTranche f
  let k := p.kind
  let r := foreignRelated f.relation
  let i := evaluatedTranche f
  let focal := baseScheduleValid x && k != .unrelated
  let gross := fun v => amountIf (focal && v) f.grossAfterNetting
  let n := fun v => amountIf (focal && v) (netFBC (bases954 (groupItems954 x)) i)
  let same := relatedAtHome p r f.specialInterest
  let dealer := dealerIncome p
  let commodity := k == .commodity
  let hedge := commodity && p.identifiedOrdinaryOr1231Hedge
  let salary := k == .personalService
  let through := k == .partnership && quarterOrMore p.capitalOrProfitsMaximum
  let yes := fun v => instructionIf (focal && v)
  [n (regularFBC i),n (ordinaryYield k || k == .annuity),
   n (passiveGainKind k),n (k == .yieldAsset),n (k == .trustFund || k == .partnership),
   n (k == .idleAsset),gross (passiveGainKind k && p.inventory),
   n commodity,gross hedge,gross (commodity && p.activeAndSubstantiallyAllOrdinary),
   yes (k == .currency) "Test the currency basket under (D).",n (k == .currency),
   n (k == .interestEquivalent),n (k == .swap),
   yes p.swapReclassifiedToHedgedItem "Classify the derivative with its hedged item.",
   n (k == .substituteDividend),n (salary && !p.dispositionOfServiceContract),
   yes (salary && p.designatedByOthers) "Performer chosen by another.",
   yes (salary && p.namedInContract) "Performer named in contract.",
   ratioIf (focal && salary) p.namedServiceOwnerHigh.owned p.namedServiceOwnerHigh.total ++
     n (salary && p.dispositionOfServiceContract),
   gross (activeUnrelatedLease p r),gross (exportInterest954 p f.specialInterest),gross dealer,
   gross (dealer && !(k matches .dividend | .interest | .interestEquivalent | .substituteDividend)),
   gross (dealer && p.securitiesDealerLocalBusinessAndAntiAbuse),
   gross same,gross (same && (k == .dividend || k == .interest)),gross (same && rentalOrRoyalty k),
   gross p.paymentThroughCorporatePartner,gross (p.lowersPayerSubpart || p.increasesQualifiedDeficit),
   yes (k == .dividend && !p.heldDuringAccumulation) "Same-country accumulated dividend exception unavailable.",
   n through,ratioIf (focal && k == .partnership) p.capitalOrProfitsMaximum.owned p.capitalOrProfitsMaximum.total,
   gross hedge,yes hedge "Commodity hedge under modified §1221.",
   yes hedge "Disregard §1221(b)(2)(A)(ii).",yes hedge "Ordinary or §1231(b) property.",
   yes hedge "Test the controlled corporation.",yes hedge "Timely identified.",
   yes commodity "Omit dealer commodities in the substantially-all test.",
   yes (commodity && r) "Apply related-party commodity regulations.",
   gross (relatedLookThrough p r),gross (p.increasesQualifiedDeficit && k != .dividend),
   yes (relatedLookThrough p r) "Related-CFC look-through applies in 2025."]
def foreignOperationsFindings (x : CompanyBaseSchedule) : List Finding :=
  let f := x.focal
  let s := saleTranche f
  let v := serviceTranche f
  let r := f.relation
  let related := foreignRelated r
  let b := evaluatedTranche f
  let ok := baseScheduleValid x
  let sale := ok && (f.transaction matches .sale _)
  let svc := ok && (f.transaction matches .services _)
  let n := fun p => amountIf (ok && p) (netFBC (bases954 (groupItems954 x)) b)
  let yes := fun p => instructionIf (ok && p)
  [n (sale && regularFBC b),yes (sale && !s.madeInCountry) "Produced elsewhere.",
   yes (sale && !s.soldForUseInCountry) "Used elsewhere.",
   yes (sale && s.agriculturalNotMarketableUS) "Agricultural exclusion.",
   yes (sale && s.offshoreBranchDeemedSubsidiary) "Retest as separate subsidiary.",
   yes related "Related counterparty.",yes (Overseas.controlled r.directReverseOrIndirect) "Direct, reverse or indirect control.",
   yes (commonForeignControl r) "Common control.",yes related "More than half by vote, value or beneficial interest.",
   n (sale && timberSaleRule s),n (sale && s.rawTimber865),n (sale && s.milledSuchTimberOutsideUS),
   yes (sale && timberSaleRule s) "Subpart G unavailable.",
   n (svc && regularFBC b),yes (svc && (related || v.forOrOnBehalfOfRelated)) "Related services.",
   yes (svc && v.performedAbroad) "Services performed outside country of organization.",
   yes (svc && (v.sellerProducedGoodsBeforeSale || v.offerOfOwnGoods)) "Own-goods services excluded.",
   yes (svc && v.sellerProducedGoodsBeforeSale) "Performed before own-goods sale.",
   yes (svc && v.offerOfOwnGoods) "Offer or efforts to sell own goods.",
   yes (svc && (v.otherwiseExempt953eOrDealer || activeEarningsException f)) "Dealer, insurance or active financing exclusion.",
   yes true "Former shipping category repealed.",yes true "Former oil-related category repealed."]
def completeForeignBase (x : CompanyBaseSchedule) : List Finding :=
  let f := x.focal
  foreignBaseFindings x ++ holdingCompanyFindings x ++ foreignOperationsFindings x ++
    financingTests (f.finance.getD (foreignLending 31)) (baseScheduleValid x && f.finance.isSome) f.grossAfterNetting ++
    exemptInvestmentRows (f.reserves.getD (investedReserves 0)) (baseScheduleValid x && f.reserves.isSome) f.grossAfterNetting
end TaxLaw.CorporateEarningsLaw
