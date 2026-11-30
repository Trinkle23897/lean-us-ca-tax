import TaxLaw.InventorySaleAndRelatedRents
import TaxLaw.EarningsOfRealtyTrusts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Funds California EntityIncomeLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure DistributionNoncash where
  with467 : Nat := 0
  without467 : Nat := 0
  exchangeIncome : Nat := 0
  determination860 : Bool := false
  reasonableNoWillful : Bool := false
  inclusions : Nat := 0
  received : Nat := 0
  cancellation : Nat := 0
  deriving Repr, ToJson, FromJson

def noncashSources (x : DistributionNoncash) :=
  let exchange := if x.determination860 && x.reasonableNoWillful then x.exchangeIncome else 0
  (x.with467-x.without467) + exchange + (x.inclusions-x.received) + x.cancellation

def excessHundredth (x : DistributionNoncash) (ordinary : Nat) :=
  100*noncashSources x - 5*ordinary

/-- These are amounts for a separate qualified trust and beneficial
    holder after year attribution, entitlement and designation review. -/
structure RealtyHolder where
  netGain : Nat := 0
  designatedThisGain : Nat := 0
  allGainDesignations : Nat := 0
  noticeCapitalTimely : Bool := false
  gainDividendsPaid : Nat := 0
  retainedGainDesignatedOnTime : Nat := 0
  shareIfPaid : Nat := 0
  exception897 : Bool := false
  recognizedGainForShortLoss : Nat := 0
  loss : Nat := 0
  heldAtMostSixMonths : Bool := false
  periodicLiquidationExcepted : Bool := false
  declared : Date := ⟨2025,12,12⟩
  record : Date := ⟨2025,12,19⟩
  paid : Date := ⟨2026,1,31⟩
  qualifiedThisYear : Nat := 0
  priorTaxableAnd337d : Nat := 0
  priorTaxIncluding337d : Nat := 0
  distributedNonqualifyingEP : Nat := 0
  noticeQDIWithin60 : Bool := false
  designatedQDIForHolder : Nat := 0
  aggregateQDI : Nat := 0
  aggregateCoveredGainDesignation : Nat := 0
  allDividendsIncluding858 : Nat := 0
  deriving Repr, ToJson, FromJson

def dividendGainReit (z : RealtyHolder) :=
  if !z.noticeCapitalTimely then 0
  else if z.allGainDesignations > z.netGain then
    DRD.ratio z.netGain z.allGainDesignations z.designatedThisGain
  else z.designatedThisGain

def longLossReit (z : RealtyHolder) :=
  if z.heldAtMostSixMonths && !z.periodicLiquidationExcepted then
    min z.loss z.recognizedGainForShortLoss else 0

def qdiLimitReit (z : RealtyHolder) :=
  z.qualifiedThisYear + (z.priorTaxableAnd337d-z.priorTaxIncluding337d) + z.distributedNonqualifyingEP

def qualifiedReitPayout (z : RealtyHolder) : Option Nat := do
  if !z.noticeQDIWithin60 then return 0
  guard (z.designatedQDIForHolder <= z.aggregateQDI && z.aggregateQDI <= qdiLimitReit z &&
    z.aggregateQDI+z.aggregateCoveredGainDesignation <= z.allDividendsIncluding858)
  return z.designatedQDIForHolder

def deemedReitCash (z : RealtyHolder) :=
  z.declared.valid && z.record.valid && z.paid.valid && z.declared.month >= 10 &&
    z.declared.year == z.record.year && z.record.month >= 10 &&
    z.paid.year == z.record.year + 1 && z.paid.month == 1

/-- The ordinary 2025 book has the scope of Funds.LeaseReturn including
    its normalized gross-income margin. Redetermination and excess
    noncash in that record are recomputed from the detailed schedules. -/
structure TrustLedgers where
  inventory : LeaseReturn
  noncash : DistributionNoncash := {}
  related : RentAllocation := {}
  secretaryWaivedForPriorExciseDistributions : Bool := false
  separateTimberProperty : TimberProperty := {}
  separateShareholder : Option RealtyHolder := none
  deriving Repr, ToJson, FromJson

def trustLedger (p : TrustLedgers) : LeaseReturn :=
  let r := {p.inventory with redeterminedTaxBase := redeterminedCharge p.related, excessNoncash := 0}
  let ordinary := regularIncome r - otherLevies r
  let afterSeized := r.eligibleForeclosureNet - regular false r.eligibleForeclosureNet
  -- Round the required distribution only once and up to a whole dollar.
  let minimum := (90*(ordinary+afterSeized) - excessHundredth p.noncash ordinary + 99)/100
  { r with excessNoncash := minimumPaid r - minimum }

def taxFromTrustLedger (ca : Bool) (p : TrustLedgers) : Option PropertyTax :=
  let r := trustLedger p
  if p.secretaryWaivedForPriorExciseDistributions && saleReturnValid r && qualified (testsAfter r)
  then some (reitBill ca r) else taxOnRealty ca r

def inventoryAndEarnings (p : TrustLedgers) : List Finding :=
  let rule := instructionIf true
  let r := trustLedger p
  let waived := p.secretaryWaivedForPriorExciseDistributions
  let valid := saleReturnValid r
  let met := (taxFromTrustLedger false p).isSome
  let tax := instructionIf met
  let b := reitBill false r
  let j := (testsAfter r).income
  let cure := met && discrepancy j > 0
  let ordinary := regularIncome r - otherLevies r
  let netSeized := r.eligibleForeclosureNet - b.foreclosureTax
  let z := p.separateShareholder.getD {}
  let gain := p.separateShareholder.isSome && z.designatedThisGain <= z.allGainDesignations
  let cap := instructionIf gain
  let held := min z.retainedGainDesignatedOnTime (min z.shareIfPaid (z.netGain-z.gainDividendsPaid))
  let deemed := regular false held
  [instructionIf met "Part II applies for this year." ++ instructionIf (!met) "Retain §857(d) and §856(g) despite failure." ++ reviewIf (!valid) "Verify all classifications, inventory sale and period.",
   amountIf valid (paidTrust r),
   amountIf valid (minimumPaid r) ++ instructionIf waived "Treasury waiver for inability from earlier §4981 payouts.",
   shareIf valid (90*ordinary) 100,
   shareIf valid (90*netSeized) 100,
   shareIf valid (excessHundredth p.noncash ordinary) 100,
   rule "Apply either E&P path.",
   rule "Continuous qualification for years beginning after February 28, 1986 suffices.",
   rule "Alternatively no accumulated E&P from nonqualifying years may remain at year end.",
   instructionIf waived "Treasury accepts inability to meet the payout rule due to §4981 distributions. Non-REIT years are years outside Part II.",
   amountIf met b.regularTax,
   amountIf met b.regularBase,
   tax "Disallow Part VIII corporate deductions other than §248.",
   amountIf met (paidTrust r-r.foreclosureDividendPart),
   tax "Disregard §443(b) short-year annualization.",
   amountIf met r.eligibleForeclosureNet,
   amountIf met (otherLevies r) ++ tax "Deduct §857(b)(5),(7), §856(c)(7)(C) and (g)(5) taxes.",
   amountIf met b.taxOnProhibited ++ tax "Exclude prohibited income from the regular base.",
   amountIf (gain && !z.exception897) (dividendGainReit z),
   amountIf gain (dividendGainReit z) ++ cap "Designate gains by annual report or within 30 days. A determination increase gets 120 days. Prorate aggregate excess including §858. Shift post-December noncalendar net losses to next year.",
   amountIf (gain && !z.exception897) held ++ cap "Include designated retained gain at year end up to the hypothetical distribution. Mail notice within 60 days or with annual report.",
   amountIf gain deemed ++ cap "Credit or refund tax deemed paid by the holder.",
   amountIf gain (held-deemed),
   countIf (gain && held > 0) 30 ++ instructionIf (gain && held > 0) "Trust must pay tax on retained gains within days after year end.",
   cap "Adjust E&P of trust and corporate owners under regulations.",
   cap "Include beneficial interests and holders.",
   amountIf gain (min z.netGain z.gainDividendsPaid) ++ cap "Exclude for §172.",
   cap "Current-year loss computation.",
   cap "Prior loss absorbed under §172(b)(2).",
   instructionIf (gain && z.exception897) "Apply specified §897(h)(1) or (k)(2) exception.",
   amountIf (gain && z.exception897) 0 ++ instructionIf (gain && z.exception897) "Remove from long-term capital gains.",
   amountIf (gain && z.exception897) (dividendGainReit z+held) ++ instructionIf (gain && z.exception897) "Include as REIT dividend.",
   amountIf gain (z.netGain-z.gainDividendsPaid),
   amountIf met b.foreclosureTax,
   amountIf met r.eligibleForeclosureNet,
   tax "Include foreclosure inventory gain with FX and foreclosure income outside §856(c)(3) sources other than (F).",
   tax "Deduct directly connected costs.",
   amountIf cure (incomeCureCost j),
   shareIf cure (95*j.adjustedGross - 100*j.broad95) 100,
   shareIf cure (95*j.adjustedGross) 100,
   amountIf cure j.broad95,
   shareIf cure (75*j.adjustedGross - 100*j.realEstate75) 100,
   shareIf cure (75*j.adjustedGross) 100,
   amountIf cure j.realEstate75,
   ratioIf cure j.marginalNumerator j.marginalDenominator ++ instructionIf cure "Multiply larger shortfall by taxable-income margin before payout deduction, levies, NOL and net capital gain. Remove specified dispositions and gains from gross."]

def trustCashAndPenalties (p : TrustLedgers) : List Finding :=
  let rule := instructionIf true
  let present := p.separateShareholder.isSome
  let pay := instructionIf present
  let z := p.separateShareholder.getD {}
  let timed := present && deemedReitCash z
  let ok := present || (taxFromTrustLedger false p).isSome
  let r := trustLedger p
  let ordinary := regularIncome r - otherLevies r
  let x := p.noncash
  let exchange := x.determination860 && x.reasonableNoWillful
  let records := r.records
  [pay "Check both short-holding conditions.",
   amountIf present z.recognizedGainForShortLoss,
   instructionIf (present && z.heldAtMostSixMonths) "At most six months.",
   amountIf present (longLossReit z),
   pay "Apply holding-period adjustments.",
   pay "Apply §246(c)(3) and (4).",
   pay "Drop days after six months from ex-dividend.",
   instructionIf (present && z.periodicLiquidationExcepted) "Periodic liquidation relief to authorized extent.",
   instructionIf timed "Fourth-quarter declaration and record date.",
   dateIf timed ⟨z.declared.year,12,31⟩ ++ instructionIf timed "Shareholder receipt.",
   dateIf timed ⟨z.declared.year,12,31⟩ ++ instructionIf timed "Trust payment, subject to earlier §858 date.",
   dateIf timed z.paid,
   instructionIf ok "Exclude dividends from §243 deduction.",
   pay "QDI requires both conditions.",
   pay "Dividend received from REIT.",
   pay "Trust meets §856(a) when paid.",
   optionalAmount (if present then qualifiedReitPayout z else none),
   amountIf present (qdiLimitReit z),
   amountIf present z.qualifiedThisYear,
   amountIf present (z.priorTaxableAnd337d-z.priorTaxIncluding337d),
   amountIf present z.priorTaxableAnd337d,
   amountIf present z.priorTaxIncluding337d,
   amountIf present z.distributedNonqualifyingEP,
   amountIf (present && z.noticeQDIWithin60) z.designatedQDIForHolder ++ instructionIf (present && !z.noticeQDIWithin60) "No QDI designation by deadline.",
   pay "Apply §1(h)(11)(B).",
   rule "Protect current E&P only when neither year permits deduction.",
   rule "No deduction this year.",
   rule "No deduction in prior years.",
   rule "Deem sufficient E&P for self-classified dividends up to calendar-year required distributions. Exclude §302(a) redemptions.",
   rule "Apply purge distributions to satisfy accumulated E&P condition.",
   rule "Allocate to offending profits oldest first.",
   rule "Amount from accumulated E&P does not count under §857(b)(2)(B) or §858.",
   rule "Apply §857(d) to entities qualifying without subsection (a).",
   rule "Consult §562(e)(1) for distribution deduction.",
   shareIf true (excessHundredth x ordinary) 100,
   amountIf true (noncashSources x),
   shareIf true (5*ordinary) 100,
   rule "Aggregate four specified sources.",
   amountIf true (x.with467-x.without467),
   amountIf true x.with467,
   amountIf true x.without467,
   amountIf exchange x.exchangeIncome,
   instructionIf x.determination860 "§860(e) determination of failed §1031.",
   instructionIf x.reasonableNoWillful "Reasonable cause without willful neglect.",
   amountIf true (x.inclusions-x.received),
   amountIf true x.inclusions ++ rule "§860E(a) and §1272 instruments.",
   amountIf true x.received ++ rule "Money and FMV received in year.",
   amountIf true x.cancellation,
   rule "Annually ascertain ownership under Treasury regulations.",
   amountIf (records.failedToAscertain && !records.intentionalDisregard && !records.acceptedCauseBase) 25000,
   amountIf (records.failedToAscertain && records.intentionalDisregard && !records.acceptedCauseBase) 50000,
   amountIf (records.failedToAscertain && records.failedAdditionalRequirement && !records.acceptedCauseAdditional) (if records.intentionalDisregard then 50000 else 25000),
   amountIf true (recordsLevy records) ++ rule "Excuse failures for reasonable cause without willful neglect.",
   amountIf present z.allDividendsIncluding858 ++ reviewIf (present && z.allDividendsIncluding858 < z.aggregateCoveredGainDesignation+z.aggregateQDI) "Combined designations exceed dividends.",
   rule "Observe any Treasury proportionality requirements across shares.",
   rule "Excise on deficient distributions under §4981."]

def earningsOfReit (p : TrustLedgers) : List Finding :=
  inventoryAndEarnings p ++
    realtySaleRows (taxFromTrustLedger false p).isSome p.inventory.realPropertyInventorySale p.separateTimberProperty p.related ++
    trustCashAndPenalties p

abbrev TrustTaxPair := PropertyTax × PropertyTax

def bothTrustTaxes (q : TrustLedgers) : Option TrustTaxPair := do
  let us ← taxFromTrustLedger false q
  let ca ← taxFromTrustLedger true q
  return (us,ca)

def inventoryTaxBothRule (k : String) (q : TrustLedgers) : Option (Resolution TrustTaxPair) :=
  if ["US:857","24872","24872.7"].contains k then
    (bothTrustTaxes q).map (fun r => .onlyWhen true r r) else none

theorem inventoryTaxBoth_cases (k : String) (q : TrustLedgers) (v : TrustTaxPair) :
    resolve (inventoryTaxBothRule k) q = some v ↔ permits (inventoryTaxBothRule k) q v :=
  prescribed_effect _ _ _

def longLossHolder : RealtyHolder :=
  { netGain := 500000, designatedThisGain := 200, allGainDesignations := 1000000, noticeCapitalTimely := true,
    gainDividendsPaid := 500000, recognizedGainForShortLoss := 100, loss := 170,
    heldAtMostSixMonths := true, allDividendsIncluding858 := 1250000 }

def realtyLedgerExample (sales : Nat) : TrustLedgers :=
  { inventory := soldHouse sales, separateTimberProperty := timberCapitalized 12500,
    separateShareholder := some longLossHolder }

def noncashPayout (n : Nat) : TrustLedgers :=
  { inventory := {(soldHouse 7) with dividendsOrdinaryPaid := 449999},
    noncash := {inclusions := n} }

def penaltyBooks : TrustLedgers :=
  { inventory := {eighthSale with records := ⟨true,false,true,true,false⟩}, related := statedCharge 2500 }

theorem eighth_sale_widens_federal_tax_only :
    (bothTrustTaxes (realtyLedgerExample 7)).map (fun x => (x.1.total,x.2.total)) = some (10500,4420) ∧
    (bothTrustTaxes (realtyLedgerExample 8)).map (fun x => (x.1.total,x.2.total)) = some (50000,4420) := by decide +kernel

theorem add_one_above_five_percent_to_meet_payout :
    (bothTrustTaxes (noncashPayout 25000)).isSome = false ∧
    (bothTrustTaxes (noncashPayout 25001)).isSome = true := by decide +kernel

theorem state_mirrors_only_unexcused_record_penalty :
    (bothTrustTaxes penaltyBooks).map (fun x => (x.1.total,x.2.total)) = some (75180,29420) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
