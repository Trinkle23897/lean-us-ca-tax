import TaxLaw.ReceiptsBeyondCompensation
import TaxLaw.ServiceTransfer
import TaxLaw.EquityRevenue
import TaxLaw.RestrictedPrice

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure CompensatoryProperty where
  scopeAtClose : ReceiptsLaw.ServiceProperty
  dates : Remuneration.Grant
  properlyMadeElection : Bool
  consentedRevocation : Bool := false
  forfeited : Bool := false
  amountReceivedOnForfeiture : Nat := 0
  priceRestriction : Option ReceiptsLaw.Restricted := none
  cancelledThisYear : Bool := false
  substituted : Option ReceiptsLaw.Continuation := none
  recipient : ReceiptsLaw.MatchEmployer
  deriving Repr, ToJson, FromJson

def voluntary83b (p : CompensatoryProperty) :=
  let x := p.dates
  p.properlyMadeElection && !p.consentedRevocation && x.transfer.any
    (fun v => x.filed.any (fun d => ISO.timely83b v.day d x.holidays))

/-- The right and event ledgers must describe the same award. A sale before
    the trigger is outside subsection (a). A valid (b) election looks to transfer. -/
def propertyResult83 (p : CompensatoryProperty) : Option Remuneration.Stock :=
  let stage := ReceiptsLaw.stage83 p.scopeAtClose
  let elected := voluntary83b p
  let fact := {p.dates with filed := if elected then p.dates.filed else none}
  let existing := (Remuneration.earlier fact.transferable fact.riskEnds).any (fun x => x.day.year≤2025)
  if stage == .outside || (!elected && (stage == .priorDisposition || (stage== .vested) != existing)) then none
  else ReceiptsLaw.employee83 fact

def cancelled83 (p : CompensatoryProperty) : Nat :=
  if p.cancelledThisYear then (p.priceRestriction.map (fun r => (ReceiptsLaw.restrictedPrice r).2)).getD 0 else 0

def transferParagraphs83 (p : CompensatoryProperty) : List EstimateLine :=
  let x := p.scopeAtClose
  let g := p.dates
  let stage := ReceiptsLaw.stage83 x
  let data := propertyResult83 p
  let wage := (data.map (·.wageThisYear)).getD 0
  let applies := stage != .outside
  let b := data.isSome && voluntary83b p
  let a := data.isSome && !b
  let event := Remuneration.earlier g.transferable g.riskEnds
  let value := fun (e : Option ISO.Vest) => (e.map (·.fmv)).getD 0
  let day := data.bind (·.measured)
  let measured := quarterDate day.isSome (day.getD ⟨2025,1,1⟩)
  let atRisk := applies && (x.actionableUnder16b || x.futureSubstantialServices || x.otherForfeitureRisk)
  let insider := taxLine (applies && x.actionableUnder16b) "§16(b) imposes both restrictions."
  let price := p.priceRestriction.getD (ReceiptsLaw.cancel false)
  let formula := (ReceiptsLaw.restrictedPrice price).1
  let restricted := applies && p.priceRestriction.isSome
  let cancellation := restricted && p.cancelledThisYear
  let paid := baseLine cancellation
  let excepted := fun r => taxLine r "Outside general §83 property rules."
  let exchangeCovered := applies && p.substituted.any ReceiptsLaw.substituted
  let employer := ReceiptsLaw.payYear
    {p.recipient with includibleABorD2 := wage + (if cancellation then cancelled83 p else 0)}
  [baseLine a wage ++ missingEstimate (applies && stage != .priorDisposition && data.isNone)
      "Reconcile the restriction, 2025 vesting and election records.",
   baseLine (a && day.isSome) (value event),baseLine a g.pricePaid,
   measured ++ taxLine (stage == .priorDisposition) "Arm's-length disposition precedes transferability and vesting.",
   baseLine b (value g.transfer-g.pricePaid),baseLine b (value g.transfer),baseLine b g.pricePaid,
   baseLine (b && p.forfeited) (Remuneration.afterForfeiture g.pricePaid p.amountReceivedOnForfeiture).1 ++
     baseLine (b && p.forfeited) (Remuneration.afterForfeiture g.pricePaid p.amountReceivedOnForfeiture).2,
   taxUnless (applies && voluntary83b p) p.consentedRevocation "Use timely §83(b) election.",
   taxLine applies "Test both vesting and transferability.",
   taxLine atRisk "Subject to substantial risk of forfeiture.",
   taxLine (applies && x.canConvey && !x.riskFollowsTransferee && !x.actionableUnder16b) "Transferable.",
   insider,insider,insider,taxLine applies "Refigure basis for foreign untaxed amounts under §72(w) principles.",
   baseLine restricted formula,paid (cancelled83 p),
   taxLine (cancellation && price.noncompensatoryEstablished) "Noncompensatory character shown.",
   taxLine (cancellation && price.matchingTreatmentEstablishedOrNoDeductor) "Matching noncompensatory treatment shown.",
   paid (price.unrestrictedFMV-formula-price.cancellationCost),paid formula,paid price.cancellationCost,
   paid (cancelled83 p),excepted (!applies),excepted x.statutory421,excepted x.trust401aOrAnnuity404a2,
   excepted x.noAscertainableOptionAtGrant,excepted x.exerciseOfAscertainableOption,excepted x.life79,measured,
   taxLine exchangeCovered "Equivalent restricted property received.",
   taxLine exchangeCovered "Disregard the exchange.",taxLine exchangeCovered "Carry the restrictions and §83(a) treatment.",
   baseLine (applies && employer.isSome) (employer.getD 0)]

structure PrivateShareReview where
  deferral : ReceiptsLaw.Frozen
  notice : ReceiptsLaw.Notification
  chiefExecutive : Bool := false
  chiefFinancial : Bool := false
  deriving Repr, ToJson, FromJson

def conditions83i (p : PrivateShareReview) : List EstimateLine :=
  let f := p.deferral
  let q := f.whenChosen
  let g := q.group
  let w := q.worker
  let good := (p.chiefExecutive || p.chiefFinancial) == w.everCEOorCFOorActing
  let choice := ReceiptsLaw.sectionI q
  let entry := ReceiptsLaw.equityEntry f
  let permitted := good && (choice.getD (false,false)).2
  let milestone := fun (d : Option California.Date) =>
    quarterDate (permitted && entry.isSome && d.any (fun v => v.stamp==ReceiptsLaw.first f))
      (d.getD q.trigger)
  let reached := (entry.bind Prod.snd).isSome
  let group := ReceiptsLaw.groupEligible g == some true
  let stock := group && q.employerStockGrantedForServices && q.exerciseOrRSUSettlementAfter2017 &&
                   !q.saleBackOrCashAtFirstTrigger
  let require := fun r => taxLine (good && r) "Eligibility condition met."
  let bar := fun r => taxLine (good && r) "Excluded employee."
  let granted := if g.testRSU then g.countRSUGrants else g.countOptionGrants
  [require permitted ++ missingEstimate (!good || choice.isNone || (permitted && entry.isNone))
      "Check employee history, the grant roster and dates.",
   baseLine (permitted && entry.isSome) (if reached then f.valueAtTrigger-f.pricePaid else 0),
   numbers (permitted && reached) ((ReceiptsLaw.first f)/10000),
   milestone f.firstTransferableIncludingToEmployer,milestone f.firstExcluded,milestone f.publicTrading,
   milestone (some (ReceiptsLaw.fifth f)),milestone f.validRevocation,
   require stock,require q.exerciseOrRSUSettlementAfter2017,require (stock && !g.testRSU),require (stock && g.testRSU),
   require (q.employerStockGrantedForServices && group),require q.employerStockGrantedForServices,require group,
   taxLine q.saleBackOrCashAtFirstTrigger "Cash alternative bars deferral.",
   require group,require group,require (!g.predecessorOrIssuerPublicInEarlierYear),
   [clause (g.countEmployees>0 && g.writtenPlan) False (.rate granted g.countEmployees)],
   require (group && g.year≥2018),require g.uniform423b5,require g.differentOnlyInNonminimalShareCount,
   numbers good granted,taxLine good "Exclude §4980E(d)(4) and excluded employees from the roster.",
   require (g.year<2018),require (ReceiptsLaw.employeeStatus w).2,require (ReceiptsLaw.employeeStatus w).2,
   require (!ReceiptsLaw.barred83 w),require w.agreesToWithholdingConditions,bar (ReceiptsLaw.barred83 w),
   bar (w.calendarYearsSinceOwner416.getD 11 ≤ 10),bar w.everCEOorCFOorActing,bar p.chiefExecutive,
   bar p.chiefFinancial,bar w.family318a1OfSuch,bar (w.taxYearsSinceTopFourSEC.getD 11 ≤ 10)]

def issuerRules83i (p : PrivateShareReview) : List EstimateLine :=
  let f := p.deferral
  let q := f.whenChosen
  let b := q.lastCalendarYear
  let stock := ReceiptsLaw.repurchases b
  let result := ReceiptsLaw.sectionI q
  let required := (result.getD (false,false)).1
  let n := {p.notice with requiredForQualifiedTransfer := required}
  let others := stock.bind Prod.snd
  let blocked := fun cond => taxLine cond "Election barred."
  let valid := fun cond => taxLine (required && cond) "Notification condition met."
  [quarterDate (result == some (true,true)) q.filed,
   blocked (required && result == some (true,false)),blocked q.elected83b,blocked q.beforeElectionTradable,
   blocked (stock.any (fun x => !x.1)),baseLine stock.isSome (b.stockWithElection-b.retainedEarlier),
   taxLine (stock.isSome && b.reasonableSelection) "Reasonable selection.",baseLine stock.isSome b.stockWithElection,
   baseLine stock.isSome b.retainedEarlier,taxLine b.exhaustedOutstandingDeferralStock "Purchase of all deferral stock.",
   baseLine others.isSome (others.getD 0),taxLine true "Aggregate §414(b) employers.",
   valid (!ReceiptsLaw.failsToNotify n) ++ taxLine (ReceiptsLaw.failsToNotify n) "Notify and certify by the ordinary inclusion time.",
   valid n.certifiesQualifiedStock,valid n.timely,valid n.possibleDeferral,
   valid (n.inclusionAtTriggerValueDespiteDecline && n.withholding3401i3402t && n.employeeResponsibilities),
   baseLine required (f.valueAtTrigger-f.pricePaid),valid n.withholding3401i3402t,valid n.employeeResponsibilities,
   taxLine q.group.testRSU "Distinguish the unit itself from stock delivered at settlement."]

structure ServiceLedger83 where
  property : CompensatoryProperty
  privateStock : PrivateShareReview
  deriving Repr, ToJson, FromJson

def plans83 (p : ServiceLedger83) :=
  transferParagraphs83 p.property ++ conditions83i p.privateStock ++ issuerRules83i p.privateStock

def founderConditions (day : Nat) : ServiceLedger83 :=
  let g := ReceiptsLaw.stockDates true
  let ordinary : CompensatoryProperty :=
    {scopeAtClose := ReceiptsLaw.stockRights false, dates := {g with filed := some ⟨2025,1,day⟩},
     properlyMadeElection := true,recipient := ReceiptsLaw.yearOfServices 2025}
  ⟨ordinary,⟨ReceiptsLaw.deferral true,⟨true,true,true,true,true,true,true⟩,false,false⟩⟩

theorem service_after_deadline :
    let salary := fun d => (propertyResult83 (founderConditions d).property).map Remuneration.Stock.wageThisYear
    (salary 30,salary 31) = (some 0,some 7500) := by decide +kernel

theorem turnover_of_repurchase :
    let q := ReceiptsLaw.recordGrant
    ReceiptsLaw.sectionI q = some (true,true) ∧
    ReceiptsLaw.sectionI {q with lastCalendarYear := ReceiptsLaw.purchase 1} = some (true,false) := by decide +kernel

theorem service_rights_and_stock_positions (q : ServiceLedger83) :
    [(transferParagraphs83 q.property).length,(conditions83i q.privateStock).length,
      (issuerRules83i q.privateStock).length] = [35,37,21] := by rfl

end TaxLaw.IncomeDeductionsLaw
