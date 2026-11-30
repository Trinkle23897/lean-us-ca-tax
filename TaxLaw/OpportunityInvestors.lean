import TaxLaw.QualifiedZoneAssets

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure ZoneParticipation where
  investment : Elections.ZoneSale
  fund : AnnualQof
  sampleProperty : ZoneProperty
  exited : Option Date
  qualifiedValueOnInclusion : Option Nat
  wholeProceedsAtSale : Nat
  tenYearFMVElection : Bool
  incomeInRespectOfDecedent : Bool
  cashSharesWithoutInterveningAdjustments : Bool
  deriving Repr, ToJson, FromJson

def qualifiedShareOfSale (q : ZoneParticipation) :=
  Markets.scaled q.wholeProceedsAtSale (Elections.deferred q.investment) q.investment.subscribed

def incrementYears (q : ZoneParticipation) :=
  Markets.completeYears q.investment.invested (Elections.inclusionDate q.exited)

def tenYearFMV (q : ZoneParticipation) :=
  q.tenYearFMVElection && q.exited.any (fun d =>
    Markets.completeYears q.investment.invested d ≥ 10 && d.year ≤ 2047)

def originalGainRelease (q : ZoneParticipation) : Option Elections.IncludedZone := do
  let s := q.investment
  let original := Elections.deferred s
  let trigger := Elections.inclusionDate q.exited
  guard (q.cashSharesWithoutInterveningAdjustments && original>0 &&
    q.exited.all (fun d => d.valid && s.invested.stamp ≤ d.stamp))
  let saleBefore := q.exited.any (·.stamp ≤ trigger.stamp)
  let fmv ← if saleBefore then some (qualifiedShareOfSale q) else q.qualifiedValueOnInclusion
  let result := Elections.includeZone original (Elections.uplift original (incrementYears q)) fmv false
  let proceeds := qualifiedShareOfSale q
  let profit := if q.exited.isNone || tenYearFMV q then 0 else (proceeds : Int)-result.postBasis
  return {result with subsequentProfit := profit}

def opportunityBenefitRows (q : ZoneParticipation) : TradeRows :=
  let x := q.investment
  let deferred := Elections.deferred x
  let eligible := deferred>0
  let point := Elections.inclusionDate q.exited
  let release := originalGainRelease q
  let made := release.isSome
  let result := release.getD ⟨0,0,0,0,0⟩
  let f := q.fund
  let a := assessZoneFund f
  let tested := a.isSome
  let r := a.getD ⟨none,0,0,false,false,[],0,0⟩
  let p := q.sampleProperty
  let yes := heldInZone p
  let stock := p.kind == .domesticStock
  let equity := p.kind == .domesticPartnership
  let business := p.operatingAtIssue
  let b := business.getD ⟨0,0,false,0,0,false⟩
  let goods := p.kind == .purchased || p.kind == .leased
  let grace := businessGraceEnds p
  let mixed := eligible && deferred < x.subscribed
  let penalty := tested && !r.passesForm
  let assets := f.throughDecember.map snapshotProperty
  let fmv := if q.exited.any (·.stamp ≤ point.stamp) then qualifiedShareOfSale q
    else q.qualifiedValueOnInclusion.getD 0
  [[traceIf eligible "Elected legacy eligible gain from unrelated party"],
   [valueIf eligible deferred],[dateIf eligible point],
   [traceIf eligible "Ten-year election available subject to conditions"],
   [traceIf (!eligible) "No legacy deferral"],
   [traceIf x.priorElectionOnGain "Election already in effect"],
   [traceIf (x.realized.year>2026 || x.invested.year>2026) "Evaluate post-2026 investment under amended law"],
   [dateIf eligible point],[dateIf (eligible && q.exited.isSome) (q.exited.getD point)],
   [dateIf eligible ⟨2026,12,31⟩],[valueIf made result.originalGainNow],
   [valueIf made (min deferred fmv)],[valueIf made result.previousBasis],
   [valueIf eligible 0],[valueIf made result.stepUpForIncluded],
   [valueIf (eligible && incrementYears q≥5) (Markets.percentDollars deferred 10)],
   [valueIf (eligible && incrementYears q≥7) (Markets.percentDollars deferred 5)],
   [valueIf (made && tenYearFMV q) (qualifiedShareOfSale q)],
   [traceIf tested "Certified QOF"],
   [ratioIf tested r.averagePercent 100,checkIf (tested && r.passesForm != r.passesUnrounded)
      "Form 8996 rounded average differs from exact §1400Z-2(d)(1) test"],
   [ratioIf (tested && r.initialPercent.isSome) (r.initialPercent.getD 0) 100],
   [ratioIf tested r.endPercent 100],[traceIf yes "Eligible zone property"],
   [traceIf (yes && stock) "QOZ stock"],[traceIf (yes && equity) "QOZ partnership interest"],
   [traceIf (yes && goods) "Tangible business property"],
   [traceIf (yes && stock) "Domestic corporation"],[dateIf (stock && p.originalIssueSolelyForCash) p.acquired],
   [traceIf (stock && (p.organizedForBusiness || business.any operatingInZone)) "Business at issue or newly organized"],
   [ratioIf stock p.operatingTimeBP 10000],[traceIf (stock && p.redemptionsBarred) "§1202(c)(3) redemption exclusion"],
   [traceIf (yes && equity) "Domestic capital or profits interest"],
   [dateIf (equity && p.originalIssueSolelyForCash) p.acquired],
   [traceIf (equity && (p.organizedForBusiness || business.any operatingInZone)) "Business at issue or newly organized"],
   [ratioIf equity p.operatingTimeBP 10000],[traceIf (yes && goods) "Tangible trade or business property"],
   [dateIf (goods && p.eligible179OrLeaseRules) p.acquired],
   [traceIf (goods && (p.originalUseByFund || zoneImproved p)) "Original use or substantial improvement"],
   [ratioIf goods p.shareOfTimeAtLeast70PercentUseBP 10000],
   [valueIf goods p.additionsThrough30Months,ratioIf goods p.startingBasis (if ruralLowerTest p then 2 else 1)],
   [traceIf goods "Apply related-person rule using 20% substitution"],
   [traceIf (business.any operatingInZone) "Zone business"],
   [ratioIf business.isSome b.tangiblePercentBP 10000],
   [ratioIf business.isSome b.localActiveIncomeBP 10000,ratioIf business.isSome b.activeIntangibleBP 10000,
      ratioIf business.isSome b.nonqualifyingFinancialBP 10000],
   [traceIf b.disqualified144 "Excluded §144 activity"],
   [dateIf grace.isSome (grace.getD p.measure)],
   [dateIf grace.isSome (ISO.afterMonths (p.heldByBusinessCeasedQualifying.getD p.measure) 60)],
   [dateIf p.disposed.isSome (p.disposed.getD p.measure)],
   [traceIf mixed "Mixed investment"],[countIf mixed 2],[valueIf mixed deferred],
   [valueIf mixed (x.subscribed-deferred : Nat)],[valueIf eligible deferred],
   [traceIf x.relatedAfterTwentySubstitution "Related under §267 or §707"],
   [traceIf q.incomeInRespectOfDecedent "Apply §691 when amount omitted from decedent's own income"],
   [checkIf (!f.monthlyDatesValuationReinvestmentAndStatusVerified) "Verify QOF regulations"],
   [traceIf f.corporationOrPartnershipCertified "Fund certification"],
   [traceIf tested "Reinvestment period and monthly valuation reviewed"],
   [checkIf (!q.cashSharesWithoutInterveningAdjustments) "Review nonqualifying transactions or abuse"],
   [ratioIf penalty r.penaltyCents 100],
   traceIf penalty "Monthly shortfall" :: assets.map (fun s => ratioIf penalty (gapCents s) 100),
   ratioIf penalty 90 100 :: assets.map (fun s => ratioIf penalty (9*s.total) 10),
   countIf penalty assets.length :: assets.map (fun s => valueIf penalty s.owned),
   [ratioIf penalty 7 1200],[ratioIf (penalty && f.partnership) r.partnerCents 100],
   [valueIf (penalty && f.reasonableCause) 0]]

structure LocalInvestor where
  owner : Personal.Input
  facts : ZoneParticipation
  investorTreatmentAndFundContinuingVerified : Bool
  deriving Repr, ToJson, FromJson

structure AnnualZoneRate where
  investor : TaxedPositions
  subscriptionDeferred : Nat
  regularSubscription : Nat
  trigger : Option Date
  release : Option Elections.IncludedZone
  separateFund : QofCompliance
  deriving Repr, DecidableEq, ToJson

def opportunityReturn (x : LocalInvestor) : Option AnnualZoneRate := do
  let q := x.facts
  let s := q.investment
  guard (x.investorTreatmentAndFundContinuingVerified && q.cashSharesWithoutInterveningAdjustments &&
    !q.incomeInRespectOfDecedent && operativeTract q.sampleProperty.tract s.invested)
  let fund ← assessZoneFund q.fund
  match q.exited with
  | none =>
    let r ← (Elections.newPlace ⟨x.owner,s,true⟩).toOption
    let taxes := positionReturn (Markets.dual r.includedFederally r.alreadyIncludedCA) r.owner
    return ⟨taxes,r.postponed,r.ordinaryCashInvestment,r.mandatoryBy,none,fund⟩
  | some d =>
    guard (d.valid2025 && s.invested.year < 2025 && Markets.possible s.invested d)
    let released ← originalGainRelease q
    let dfr := Elections.deferred s
    let ordinaryCost := s.subscribed-dfr
    let ordinaryGain := (q.wholeProceedsAtSale : Int)-qualifiedShareOfSale q-ordinaryCost
    let lt := Markets.laterYear s.invested d
    let us := (Markets.categorized s.longTermGain released.originalGainNow).plus
      (Markets.categorized lt (released.subsequentProfit+ordinaryGain))
    let ca := Markets.categorized lt ((q.wholeProceedsAtSale : Int)-s.subscribed)
    let taxes ← passivePositions x.owner (Markets.dual us ca)
    return ⟨taxes,dfr,ordinaryCost,some d,some released,fund⟩

def opportunityReturnsRule (k : String) (q : LocalInvestor) : Option (Resolution AnnualZoneRate) := do
  guard (k == "US:1400Z–1" || k == "US:1400Z–2")
  let y ← opportunityReturn q
  return .onlyWhen true y y

theorem opportunityReturns_exact (k : String) (x : LocalInvestor) (v : AnnualZoneRate) :
    resolve (opportunityReturnsRule k) x = some v ↔ permits (opportunityReturnsRule k) x v :=
  prescribed_effect _ _ _

def zoneMembership (day : Nat) : ZoneParticipation :=
  let fund : AnnualQof := ⟨1,List.replicate 12 ⟨100000,95000,0,none⟩,true,false,0,false,true⟩
  ⟨(Elections.newTract day).transaction,fund,ruralBuilding 4,none,none,0,false,false,true⟩

def fundEntryOn (day : Nat) : LocalInvestor :=
  ⟨Markets.pay 135000,zoneMembership day,true⟩

def splitEquityZone : LocalInvestor :=
  let exit := Elections.sellZone 7
  let inputs := {zoneMembership 17 with
    investment := {exit.original with subscribed := 200000},exited := some exit.exited,wholeProceedsAtSale := 250000}
  ⟨exit.person,inputs,true⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem late_investment_or_prior_year_inclusion :
    (opportunityReturn (fundEntryOn 17)).map (·.subscriptionDeferred) = some 55000 ∧
    (opportunityReturn (fundEntryOn 18)).map (·.subscriptionDeferred) = some 0 ∧
    (opportunityReturn splitEquityZone).map (fun s =>
      (s.investor.recognized.federal.capital.short,s.investor.recognized.federal.capital.long,
       s.investor.recognized.california.capital.long)) = some (85000,50000,50000) :=
  by decide +kernel

inductive ZoneAssets where
  | tract (facts : CensusPeriod)
  | benefits (facts : ZoneParticipation)
  deriving Repr, ToJson, FromJson

def opportunityZonesPlan : ZoneAssets → Plan TradeEffect
  | .tract x => ⟨"US:1400Z–1",designationRows x⟩
  | .benefits x => ⟨"US:1400Z–2",opportunityBenefitRows x⟩

abbrev opportunityZonesRule := readPlan opportunityZonesPlan
theorem opportunityZones_cases (k : String) (x : ZoneAssets) (v : Judgments TradeEffect) :
    resolve (opportunityZonesRule k) x = some v ↔ permits (opportunityZonesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
