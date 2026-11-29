import TaxLaw.StateGains
import TaxLaw.Households

namespace TaxLaw.Assets
open SourceReading

-- Keep the date of original issue, the first holding date after
-- §1223, and the taxable-year start distinct. PL 119-21 §70431.
def exclusionRate (first disposition : Nat) (empowermentThrough2018NotDC : Bool) :=
  match QSBS.tier first disposition with
  | .unavailable => 0
  | .half => if 20001221 < first && first ≤ 20090217 && empowermentThrough2018NotDC then 60 else 50
  | .threeQuarters => 75
  | .full => 100

theorem special_rate (d e : Nat) (k : QSBS.tier d e = .half) :
    exclusionRate d e true = 60 ↔ 20001221 < d ∧ d ≤ 20090217 := by
  simp [exclusionRate,k]

-- §1202(b)(5), (d), PL 119-21. Dollar increase computed under
-- §1(f)(3) with base 2025; not estimated here for future years.
def indexedLimit (start base increase : Nat) :=
  if start < 20270101 then base else base + 10000*((increase+5000)/10000)

structure IssuerLimits where
  start : Nat
  separate : Bool
  previousEitherVintage : Nat
  takenOnOldThisYear : Nat
  earlierNewEligibleExceededApplicableDollarLimit : Bool
  indexedIncreaseOn15M : Nat
  totalBasisIgnoringLaterAdds : Nat

def applicableDollar (x : IssuerLimits) (later : Bool) : Nat :=
  if !later || x.start ≤ 20250704 then
    (if x.separate then 5000000 else 10000000) - x.previousEitherVintage
  else if x.earlierNewEligibleExceededApplicableDollarLimit then 0
  else
    let cap := indexedLimit x.start 15000000 x.indexedIncreaseOn15M
    (if x.separate then cap/2 else cap) - (x.previousEitherVintage + x.takenOnOldThisYear)

-- This is ONE issuer's basis limb. Do not apply it independently
-- to each lot. Mixed-vintage dispositions require a joint allocation.
def issuerTerms (x : IssuerLimits) (later : Bool) :=
  (applicableDollar x later,10*x.totalBasisIgnoringLaterAdds)

theorem calendar2025 (x : IssuerLimits) (b : Bool) (old : x.start = 20250101) :
    max (issuerTerms x b).1 (issuerTerms x b).2 =
      QSBS.oldLimit x.separate x.previousEitherVintage x.totalBasisIgnoringLaterAdds := by
  simp [issuerTerms,applicableDollar,old,QSBS.oldLimit]

def assetCeiling (issued start increase : Nat) :=
  if issued ≤ 20250704 then 50000000 else indexedLimit start 75000000 increase

theorem issue_cutover (start z : Nat) (old : start < 20270101) :
    assetCeiling 20250704 start z = 50000000 ∧ assetCeiling 20250705 start z = 75000000 := by
  simp [assetCeiling,indexedLimit,old]

def control (votePPM valuePPM : Nat) : Bool := votePPM > 500000 || valuePPM > 500000

inductive Entity where | partnership | sCorp | ric | commonTrust | other
  deriving DecidableEq

structure Pass where
  entity : Entity
  qsbsSaleWithHoldingAsIndividual : Bool
  heldContinuouslyFromAcquisition : Bool
  attributableGrossGain : Nat
  asIfOriginalInterest : Nat
  proportionateBasis : Nat

def passthrough (p : Pass) : Option (Nat × Nat) :=
  if p.entity != .other && p.qsbsSaleWithHoldingAsIndividual && p.heldContinuouslyFromAcquisition
    then some (min p.attributableGrossGain p.asIfOriginalInterest, p.proportionateBasis) else none

theorem early_share (p : Pass) (g b : Nat) (h : passthrough p = some (g,b)) :
    p.heldContinuouslyFromAcquisition ∧ g ≤ p.asIfOriginalInterest ∧ b = p.proportionateBasis := by
  unfold passthrough at h; grind

structure Reorganization where
  priorQSBS : Bool
  stockExchange368 : Bool
  stockExchange351 : Bool
  controlsImmediately368c : Bool
  issuerQualifiedThen : Bool
  recognizedButForNonrecognition : Nat
  previousFirstTransferCap : Option Nat

inductive Continuity where
  | noSpecialTreatment | sameStockPeriod | sameMannerAndContinuousPeriod
  | oldDate (firstLimitation : Option Nat)
  deriving DecidableEq

def preserve (r : Reorganization) : Continuity :=
  if r.priorQSBS && (r.stockExchange368 || (r.stockExchange351 && r.controlsImmediately368c)) then
    .oldDate (r.previousFirstTransferCap.orElse (fun _ =>
      if r.issuerQualifiedThen then none else some r.recognizedButForNonrecognition))
  else .noSpecialTreatment

theorem first_ceiling (r : Reorganization) (n : Nat) (cap : r.previousFirstTransferCap = some n) :
    preserve r = .noSpecialTreatment ∨ preserve r = .oldDate (some n) := by
  unfold preserve; split <;> simp [cap]

-- Include related persons. A valid election entails a deemed
-- sale at market value on the FIRST hedge day.
def hedge (offsetting : Bool) (firstHeld hedgeStart : Nat) (elect : Bool) : Option Bool :=
  if !offsetting then some false
  else if QSBS.tier firstHeld hedgeStart != .unavailable && elect then some true
  else none

theorem mandatory_election (held began : Nat) : hedge true held began false = none := by
  simp [hedge]

inductive QSIssue where
  | directSale2025 (separate : Bool) (lot : QSBS.Stock)
  | rateAfterTacking (first sold : Nat) (qualifyingZonePortion : Bool)
  | limits (x : IssuerLimits) (newVintage : Bool)
  | jointGainUsed (amount : Nat)
  | groupAssets (cash : Nat) (adjustedOrContributedFMVBased : List Nat)
  | assetLimit (issued start increase : Nat)
  | shares (vote value : Nat)
  | operations (p : QSBS.AssetPeriod)
  | qualifyStartupResearchOrSoftware (futureQualifiedStartup195Or174Or174AOr41 active543d1Software : Bool)
  | conversion (solelySameIssuerQSBS : Bool)
  | qualifyingPass (x : Pass)
  | transferred (giftDeath partnershipToPartnerMeetingModifiedG : Bool)
  | exchange (r : Reorganization)
  | propertyBasis (ordinary contributionFMV : Nat)
  | shortPosition (offsetting : Bool) (held hedgeStart : Nat) (elect : Bool)
  | regulations

inductive QSEffect where
  | directOutcome (result : Except String QSBS.Split)
  | amount (n : Nat)
  | capLimbs (dollars basis : Nat)
  | futureEachSpouseHalfDollars (u : Nat)
  | test (eligible : Bool)
  | fromEntity (recognized : Option (Nat × Nat))
  | preserve (p : Continuity)
  | shortSale (mustDeemAtFMV : Option Bool)
  | consult1244d2AndAntiAvoidanceRegulations

def businessStock : QSIssue → QSEffect
  | .directSale2025 f s => .directOutcome (QSBS.calculate f s)
  | .rateAfterTacking f d z => .amount (exclusionRate f d z)
  | .limits x b => let pair := issuerTerms x b; .capLimbs pair.1 pair.2
  | .jointGainUsed n => .futureEachSpouseHalfDollars n
  | .groupAssets c xs => .amount (c+xs.sum)
  | .assetLimit d s i => .amount (assetCeiling d s i)
  | .shares v w => .test (control v w)
  | .operations p => .test (QSBS.active p)
  | .qualifyStartupResearchOrSoftware b c => .test (b || c)
  | .conversion v => .preserve (if v then .sameStockPeriod else .noSpecialTreatment)
  | .qualifyingPass x => .fromEntity (passthrough x)
  | .transferred g p => .preserve (if g || p then .sameMannerAndContinuousPeriod else .noSpecialTreatment)
  | .exchange x => .preserve (preserve x)
  | .propertyBasis b v => .amount (max b v)
  | .shortPosition e d s y => .shortSale (hedge e d s y)
  | .regulations => .consult1244d2AndAntiAvoidanceRegulations

def smallBusiness : Article "US:1202" :=
  ⟨direct (fun x : Bool × QSIssue => !x.1) (fun x => businessStock x.2)⟩

-- Beyond the runnable direct-lot facts, §1045(b)(5) requires
-- comparable §1202(f)-(k) findings. Do not tack §1223 periods for
-- the >6-month condition. Amount assigned cannot include ordinary gain.
structure GeneralRoll where
  noncorporate : Bool
  ordinaryIncome : Bool
  soldQSBS : Bool
  validElection : Bool
  holdingOverSixActualMonths : Bool
  similar1202RulesSatisfied : Bool
  realized : Nat
  gain : Nat
  date : Date
  /-- Verified §1012 purchases in order. Tacking ignored. -/
  purchases : List Roll.Replacement

def participates (x : GeneralRoll) :=
  x.noncorporate && x.soldQSBS && x.validElection && x.holdingOverSixActualMonths &&
    x.similar1202RulesSatisfied && x.gain ≤ x.realized
def delayed (x : GeneralRoll) := Roll.postpone x.gain x.realized (Roll.costTotal x.date x.purchases)
def deferred (x : GeneralRoll) :=
  if participates x && !x.ordinaryIncome then delayed x else 0

theorem election_required (x : GeneralRoll) :
    Rules.Clauses (participates x) x.ordinaryIncome 0 (delayed x) 0 (deferred x) := by
  unfold Rules.Clauses deferred; grind

def reinvest : Article "US:1045" :=
  ⟨checked participates GeneralRoll.ordinaryIncome delayed (fun _ => 0) deferred
    (by intro x h; simp [deferred,h]; split <;> simp_all)⟩

theorem resident_roll (s : Roll.Sale) (q : Bool) (h : s.original.gain ≤ s.amountRealized) :
    deferred ⟨true,false,q,s.elective1045,Roll.moreThanSix s.original,true,s.amountRealized,
      s.original.gain,s.original.sold,s.purchases⟩ = (Roll.transfer s q).postponed := by
  simp [deferred,delayed,participates,Roll.transfer,h,Bool.and_comm]

end TaxLaw.Assets
