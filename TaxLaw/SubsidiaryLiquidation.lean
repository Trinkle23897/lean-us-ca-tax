import TaxLaw.CorporateSharePaths
import TaxLaw.CompleteLiquidation
import TaxLaw.ShareholderReorganization
import TaxLaw.CurrentAndAccumulatedProfits

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- Reg. §1.332-2. The last date is either completion or the date
-- through which liquidation status and every ownership change
-- have been established. Legal dissolution is not the test.
structure WindupDates where
  adopted : Date
  first : Date
  closeOfFirstTaxYear : Date
  on : Date
  through : Date
  allTransferred : Bool
  seriesUnderPlan : Bool
  scheduledEnd : Option Date := none
  allStockCancelledUnderPlan : Bool
  remainedInLiquidation : Bool
  reorganizationInstead361 : Bool := false
  annualWaiversAndRequestedBondsFiled : Bool := false
  derivesFromShareholderResolution : Bool := false
  minority354And361Transfers : Bool := false
  deriving Repr, ToJson, FromJson
def latest332 (p : WindupDates) := ISO.afterMonths p.closeOfFirstTaxYear 36
def calendarWindup (p : WindupDates) :=
  [p.adopted,p.first,p.closeOfFirstTaxYear,p.on,p.through,latest332 p].all Date.valid &&
    p.adopted.stamp ≤ p.first.stamp && p.first.stamp ≤ p.on.stamp && p.on.stamp ≤ p.through.stamp &&
    p.first.stamp ≤ p.closeOfFirstTaxYear.stamp && p.closeOfFirstTaxYear.year ≤ p.first.year+1 &&
    p.scheduledEnd.all (fun d => d.valid && p.first.stamp ≤ d.stamp) &&
    (p.seriesUnderPlan || (p.allTransferred && p.first.stamp == p.on.stamp && p.on.stamp == p.through.stamp))
def endingTerms (p : WindupDates) : Reorg.Resolution :=
  ⟨p.allStockCancelledUnderPlan,!p.seriesUnderPlan,p.seriesUnderPlan,p.reorganizationInstead361,
   p.allTransferred && p.through.stamp ≤ p.closeOfFirstTaxYear.stamp,
   p.seriesUnderPlan && p.scheduledEnd.any (fun d => d.stamp ≤ (latest332 p).stamp),
   p.closeOfFirstTaxYear,p.through⟩

structure SubsidiaryHolding where
  since : Date
  registry : ShareRegister
  deriving Repr, ToJson, FromJson
def continuousDirect (xs : List SubsidiaryHolding) : DRD.Stake :=
  if xs.isEmpty then ⟨0,0⟩ else
    xs.foldl (fun low r =>
      let actual := shareStake r.registry .direct .value243
      ⟨min low.voteBP actual.voteBP,min low.valueBP actual.valueBP⟩) ⟨10000,10000⟩
def documentedParent (p : WindupDates) (xs : List SubsidiaryHolding) :=
  xs.head?.any (fun s => s.since.stamp == p.adopted.stamp) &&
  xs.all (fun s => s.since.valid && p.adopted.stamp ≤ s.since.stamp &&
    s.since.stamp ≤ p.through.stamp && validShareRegister s.registry &&
    totalWeight s.registry .vote > 0 && totalWeight s.registry .value243 > 0)

-- §332(d)(4) reaches periods in which neither an active business
-- nor significant ownership in one counts under the regulations.
structure ForeignWindup where
  domesticCommonParent : Bool
  directlyOwnedByThisDistributee : Bool
  assetsSubstantiallyMemberShares : Bool
  inExistenceSince : Date
  gapInCreditableExistence : Bool
  distributeeCFC957 : Bool
  deriving Repr, ToJson, FromJson
def shortExistence (on : Date) (t : ForeignWindup) :=
  t.gapInCreditableExistence || (anniversaryBefore on 5).stamp < t.inExistenceSince.stamp
def foreignHoldingCompany (on : Date) (t : ForeignWindup) :=
  t.domesticCommonParent && t.directlyOwnedByThisDistributee &&
    t.assetsSubstantiallyMemberShares && shortExistence on t
structure EndingOwner where
  dates : WindupDates
  corporation : Bool
  parentHistory : List SubsidiaryHolding := []
  receivesAtLeastSomeForShares : Bool
  foreignRecipient : Option ForeignWindup := none
  ricOrReitPaidDeduction : Option Nat := none
  phc : Option DividendLedger := none
  netPaidForShares : Nat
  basisAllocatedUnder1001 : Nat
  earlier332Claim : Bool := false
  datesHistoryAndApplicableOverridesVerified : Bool
  deriving Repr, ToJson, FromJson
def endingPerson (x : EndingOwner) : Reorg.Owner :=
  ⟨x.corporation, continuousDirect x.parentHistory, x.receivesAtLeastSomeForShares && x.dates.remainedInLiquidation,
   x.foreignRecipient.any (foreignHoldingCompany x.dates.on),
   x.foreignRecipient.any (·.distributeeCFC957),x.ricOrReitPaidDeduction.getD 0,false,false,false⟩
def validEnding (x : EndingOwner) :=
  let p := x.dates
  x.datesHistoryAndApplicableOverridesVerified && calendarWindup p &&
    (x.receivesAtLeastSomeForShares || x.netPaidForShares == 0) &&
    (!x.receivesAtLeastSomeForShares || p.seriesUnderPlan || x.netPaidForShares > 0) &&
    (if x.corporation then documentedParent p x.parentHistory else x.foreignRecipient.isNone) &&
    x.foreignRecipient.all (fun t => t.inExistenceSince.valid && (anniversaryBefore p.on 5).valid &&
      t.inExistenceSince.stamp ≤ p.on.stamp &&
      (!foreignHoldingCompany p.on t || x.ricOrReitPaidDeduction.isNone)) &&
    x.phc.all (fun s => valid316 s && s.corporateRecipient == x.corporation && s.liquidating &&
      s.planAdopted.any (fun k => k.stamp == p.adopted.stamp) &&
      s.paid.stamp == p.on.stamp && s.amount == x.netPaidForShares)
structure OwnerReceipt where
  characterization : Reorg.Character
  provisional : Bool
  recomputeEarlierYears : Bool
  dividend : Nat
  under301 : Nat
  exchange : Nat
  exchangeGain : Int
  deriving Repr, ToJson, DecidableEq
def enjoys332 (c : Reorg.Character) : Bool :=
  match c with | .nonrecognition _ => true | _ => false
def receiptAtEnd (x : EndingOwner) : Option OwnerReceipt := do
  guard (validEnding x)
  let p := x.dates
  let w := endingTerms p
  let v := endingPerson x
  let k := Reorg.treatment w v
  let eligible := enjoys332 k
  -- An unfinished first year without a long-term plan is unresolved.
  guard (p.allTransferred || !x.corporation || !DRD.held v.continuous 8000 ||
    w.seriesPlannedInThreeYears || p.closeOfFirstTaxYear.stamp < p.through.stamp)
  guard (!eligible || w.allWithinOneTaxableYear || p.annualWaiversAndRequestedBondsFiled)
  let reopen := x.earlier332Claim && !eligible
  match k with
  | .other => return ⟨k,false,reopen,0,0,0,0⟩
  | .nonrecognition d => return ⟨k,!p.allTransferred,false,d,0,0,0⟩
  | .see301 => return ⟨k,false,reopen,0,x.netPaidForShares,0,0⟩
  | .stockExchange =>
    guard x.receivesAtLeastSomeForShares
    let d := (x.phc.map additionalHolding).getD 0
    let amount := x.netPaidForShares-d
    return ⟨k,false,reopen,d,d,amount,(amount:Int)-x.basisAllocatedUnder1001⟩

def singleWindup : WindupDates :=
  {adopted := ⟨2025,3,31⟩, first := ⟨2025,12,31⟩, closeOfFirstTaxYear := ⟨2025,12,31⟩,
   on := ⟨2025,12,31⟩, through := ⟨2025,12,31⟩, allTransferred := true, seriesUnderPlan := false,
   allStockCancelledUnderPlan := true, remainedInLiquidation := true, derivesFromShareholderResolution := true}
def windingParent (votes : Nat) : EndingOwner :=
  {dates := singleWindup, corporation := true, parentHistory := [⟨singleWindup.adopted,simpleOwners votes 8000⟩],
   receivesAtLeastSomeForShares := true,netPaidForShares := 80000,basisAllocatedUnder1001 := 68000,
   datesHistoryAndApplicableOverridesVerified := true}
def threeYearWinding (last : Date) (finished : Bool) : EndingOwner :=
  let p : WindupDates := {singleWindup with
    adopted := ⟨2022,6,1⟩,first := ⟨2022,7,1⟩,closeOfFirstTaxYear := ⟨2022,12,31⟩,
    on := ⟨2025,10,10⟩,through := last,scheduledEnd := some ⟨2025,12,31⟩,seriesUnderPlan := true,
    allTransferred := finished,annualWaiversAndRequestedBondsFiled := true}
  {windingParent 8000 with dates := p,earlier332Claim := true,parentHistory := [⟨p.adopted,simpleOwners 8000 8000⟩]}
def restoredParent : EndingOwner :=
  let q := threeYearWinding ⟨2025,12,31⟩ true
  {q with parentHistory := q.parentHistory ++
   [⟨⟨2025,11,1⟩,simpleOwners 8000 7999⟩,⟨⟨2025,11,2⟩,simpleOwners 8000 8000⟩]}
def progress332 (x : EndingOwner) :=
  (receiptAtEnd x).map (fun r => (r.provisional,r.recomputeEarlierYears,r.exchangeGain))
theorem failed_series_reopens_prior_receipts :
    progress332 (threeYearWinding ⟨2025,10,10⟩ false) = some (true,false,0) ∧
    progress332 (threeYearWinding ⟨2025,12,31⟩ true) = some (false,false,0) ∧
    progress332 (threeYearWinding ⟨2026,1,1⟩ true) = some (false,true,12000) ∧
    progress332 restoredParent = some (false,true,12000) := by decide +kernel
def crossBorderEnding (started : Date) (cfc : Bool) : EndingOwner :=
  {windingParent 8000 with foreignRecipient := some ⟨true,true,true,started,false,cfc⟩}
theorem foreign_parent_age_and_control :
    let form := fun d b => (receiptAtEnd (crossBorderEnding d b)).map (·.characterization)
    form ⟨2020,12,31⟩ false = some (.nonrecognition 0) ∧
    form ⟨2021,1,1⟩ false = some .see301 ∧
    form ⟨2021,1,1⟩ true = some .stockExchange := by decide +kernel
def liquidatingPersonalHolder : EndingOwner :=
  let h : DividendLedger := {fiscalFund with
    opens := ⟨2025,1,1⟩,closes := singleWindup.through,paid := singleWindup.on,
    amount := 80000,totalOrdinaryDistributions := 0,earlierDistributions := 0,beforeJanuary := 0,
    regulatedInvestmentCompany := false,personalHoldingThisYear := true,liquidating := true,
    remainingUndistributedBefore316b2 := 15000,allocableUndistributedBefore562b := 5000,
    planAdopted := some singleWindup.adopted,designatedWithProperNotice := 10000}
  {windingParent 8000 with corporation := false,parentHistory := [],phc := some h}
theorem partial_dividend_and_payment_for_stock :
    let dollars := fun x => (receiptAtEnd x).map (fun s => (s.dividend,s.exchange,s.exchangeGain))
    dollars liquidatingPersonalHolder = some (5000,75000,7000) ∧
    dollars {windingParent 8000 with ricOrReitPaidDeduction := some 7500} = some (7500,0,0) ∧
    dollars {windingParent 8000 with netPaidForShares := 0} = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
