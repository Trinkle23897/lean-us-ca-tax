import TaxLaw.EmployeeOwnership

namespace TaxLaw.Disposition
open SourceReading

/-! §1033. Use adjusted amounts after exclusions. Separate each sold
    asset before applying the special single pool for disaster proceeds.
    Time spans are calendar years, never approximated by multiples of 365. -/
structure Weather where
  solelyWeather : Bool
  draftBreedingOrDairyNotPoultry : Bool
  normalNumber : Nat
  sold : Nat
  federalAssistance : Bool
  continuesBeyondThree : Bool

def animalCount (p : Weather) :=
  if p.solelyWeather && p.draftBreedingOrDairyNotPoultry then p.sold-p.normalNumber else 0
def weatherTerms (p : Weather) := (animalCount p,if p.federalAssistance then 4 else 2,
  p.federalAssistance && p.continuesBeyondThree)

inductive Reason where
  | destroyed | stolen | seizedOrRequisitionOrCondemnationIncludingThreat
  | irrigationAcreageFederal | livestockDisease | livestockWeather (p : Weather)
  | governmentStaffordOrFloodMitigation | other

def involuntary : Reason → Bool
  | .other => false
  | .livestockWeather w => animalCount w > 0
  | _ => true

def assistedWeather : Reason → Bool
  | .livestockWeather w => animalCount w > 0 && w.federalAssistance
  | _ => false

def taking : Reason → Bool
  | .seizedOrRequisitionOrCondemnationIncludingThreat => true
  | _ => false

structure Kin where
  cCorporation : Bool
  cPartnershipMaximumCapitalOrProfitPPM : Nat
  totalPositiveRealizedInTaxYear : Nat
  related267or707 : Bool
  portionBoughtFromUnrelatedDuringPeriod : Bool
  deriving Lean.ToJson, Lean.FromJson, Repr

def restricted (k : Kin) :=
  k.cCorporation || k.cPartnershipMaximumCapitalOrProfitPPM > 500000 ||
    k.totalPositiveRealizedInTaxYear > 100000
def forbidden (k : Kin) := restricted k && k.related267or707 && !k.portionBoughtFromUnrelatedDuringPeriod

theorem related_repurchase (k : Kin) :
    Rules.Clauses (restricted k && k.related267or707) k.portionBoughtFromUnrelatedDuringPeriod
      false true false (forbidden k) := by unfold Rules.Clauses forbidden; grind

theorem gain_cutoff (g : Nat) :
    forbidden ⟨false,500000,g,true,false⟩ = true ↔ 100000 < g := by simp [forbidden,restricted]

structure Substitute where
  nonFeasibleLivestock : Bool
  weather : Bool
  soilOrOtherContamination : Bool
  farming : Bool
  real : Bool

def specialFarmUse (x : Substitute) :=
  x.nonFeasibleLivestock && x.farming && (x.soilOrOtherContamination || (x.weather && !x.real))

structure Display where
  rigidPermanentPublicAd : Bool
  timelyElection : Bool
  revokeRequested : Bool
  agencyConsent : Bool
  federal179 : Bool
  expense24356dot2 : Bool

-- RTC §24949.2(c)(1) uses an affirmative expense phrase. Only
-- report the case expressly included. No negative inference.
def displayElection (j : Jurisdiction) (p : Display) : Option Bool :=
  if !p.rigidPermanentPublicAd || !p.timelyElection || (p.revokeRequested && p.agencyConsent)
    then some false else
  match j with
  | .federal => some (!p.federal179)
  | .individualCA => some true
  | .companyCA => if p.expense24356dot2 then some true else none

structure NoticeInterval where
  election : Bool
  noticeOfReplacementOrIntentNotToReplace : Date

def floorOnAssessment (ca : Bool) (x : NoticeInterval) :=
  ISO.afterMonths x.noticeOfReplacementOrIntentNotToReplace (if ca then 48 else 36)

structure Conversion where
  reason : Reason
  disposed : Date
  earliestThreat : Option Date
  firstGainYearCloses : Date
  laterDateGranted : Option Date
  disasterHomeOrContents : Bool
  disasterInvestmentOrBusiness : Bool
  productiveOrInvestmentRealNotForSale : Bool

def condemned (ca : Bool) (x : Conversion) :=
  taking x.reason && x.productiveOrInvestmentRealNotForSale && (!ca || x.disposed.stamp > 19601231)
def replacementYears (ca : Bool) (x : Conversion) :=
  if x.disasterHomeOrContents || assistedWeather x.reason then 4
  else if condemned ca x && (!ca || x.disposed.stamp > 19761231) then 3 else 2

def conversionWindow (ca : Bool) (x : Conversion) : Nat × Nat :=
  let hi := ISO.afterMonths x.firstGainYearCloses (replacementYears ca x * 12)
  (min x.disposed.stamp (x.earliestThreat.getD x.disposed).stamp,
    max hi.stamp (x.laterDateGranted.getD hi).stamp)

structure Bought where
  date : Date
  totalEligibleCost : Nat
  costBasisPurchasedToReplace : Bool
  heldAtDisposition : Bool
  similarServiceOrUse : Bool
  stock : Bool
  votePPM : Nat
  nonvotingCountPPM : Nat
  likeKindOrAdRealInterestHeldForBusinessOrInvestment : Bool
  personalTransmissionOrStorageByNonprofitWaterUtility : Bool
  substituteLivestock : Option Substitute
  tangibleBusinessType : Bool
  parties : Kin

def control80 (p : Bought) := p.votePPM ≥ 800000 && p.nonvotingCountPPM ≥ 800000

def similarUse (ca : Bool) (x : Conversion) (p : Bought) :=
  p.similarServiceOrUse || (ca && p.personalTransmissionOrStorageByNonprofitWaterUtility) ||
    (condemned ca x && !p.stock && p.likeKindOrAdRealInterestHeldForBusinessOrInvestment) ||
    (x.disasterInvestmentOrBusiness && p.tangibleBusinessType) ||
    p.substituteLivestock.any specialFarmUse

-- §§1033(g)(2),(4), 24949.2(b)(1),(d). Stock is outside the
-- condemned real estate rule, including its third year (Pub. 544).
def boughtUnder (x : Conversion) (p : Bought) :=
  if p.stock then {x with productiveOrInvestmentRealNotForSale := false} else x

def costEligible (ca : Bool) (x : Conversion) (p : Bought) :=
  let w := conversionWindow ca (boughtUnder x p)
  p.costBasisPurchasedToReplace && w.1 ≤ p.date.stamp && p.date.stamp ≤ w.2 &&
    (x.disposed.stamp ≤ p.date.stamp || p.heldAtDisposition) && (!p.stock || control80 p) &&
    !forbidden p.parties && similarUse ca x p

theorem before_event (ca : Bool) (x : Conversion) (p : Bought)
    (early : p.date.stamp < x.disposed.stamp) (gone : p.heldAtDisposition = false) :
    costEligible ca x p = false := by simp [costEligible,gone,show ¬ x.disposed.stamp ≤ p.date.stamp by omega]

structure MoneyEvent where
  event : Conversion
  totalRealized : Nat
  gain : Nat
  elected : Bool
  buys : List Bought

structure ReplacementResult where
  recognized : Nat
  deferred : Nat
  acceptedCosts : List Nat
  deriving DecidableEq, Lean.ToJson, Repr

def moneyTerms (ca : Bool) (x : MoneyEvent) : ReplacementResult :=
  let costs := x.buys.map (fun p => if costEligible ca x.event p then p.totalEligibleCost else 0)
  let held := if x.elected then Roll.postpone x.gain x.totalRealized costs.sum else 0
  ⟨x.gain-held,held,costs⟩

theorem conversion_balance (ca : Bool) (x : MoneyEvent) (g : x.gain ≤ x.totalRealized) :
    let y := moneyTerms ca x
    y.recognized + y.deferred = x.gain ∧ y.deferred ≤ y.acceptedCosts.sum ∧
      (x.elected = false → y.recognized = x.gain) := by
  unfold moneyTerms Roll.postpone; dsimp; cases x.elected <;> simp <;> omega

-- Bases and reductions use exact fractions, never round per asset.
def basisByCost (costs : List Nat) (deferred : Nat) :=
  (max 1 costs.sum,costs.map (fun p => p * (costs.sum-deferred)))

structure Inside where
  deferredOnStock : Nat
  stockBasisAfter : Nat
  similar : Nat
  depreciableOthers : Nat
  other : Nat

def stockRemainder (x : Inside) := x.similar+x.depreciableOthers+x.other
def steps (x : Inside) :=
  let m := min x.deferredOnStock (stockRemainder x-x.stockBasisAfter)
  (min m x.similar, min (m-x.similar) x.depreciableOthers, m-x.similar-x.depreciableOthers)

theorem preserves_inside_floor (x : Inside) :
    let r := steps x
    let k := r.1+r.2.1+r.2.2
    k ≤ x.deferredOnStock ∧ stockRemainder x-k ≥ min x.stockBasisAfter (stockRemainder x) ∧
      r.2.2 ≤ x.other ∧ (r.2.2 > 0 → r.1 = x.similar ∧ r.2.1 = x.depreciableOthers) := by
  unfold steps stockRemainder; dsimp; omega

inductive ReplacementBasis where
  | property (priorBasis unspent : Nat) (signedAcknowledged : Int)
  | purchased (eligibleCosts : List Nat) (deferred : Nat) (within24943b : Bool)
  | inside (s : Inside)

inductive AdjustmentBasis where
  | carry (amount : Int)
  | byCost (divisor : Nat) (amounts : List Nat)
  | reduceProRataPerClass (limits : Nat × Nat × Nat)
  | review24947c

def postEvent (ca : Bool) : ReplacementBasis → AdjustmentBasis
  | .property old still signed => .carry ((old:Int)-still+signed)
  | .purchased ps d literal =>
    if ca && !literal then .review24947c else
    let r := basisByCost ps d
    .byCost r.1 r.2
  | .inside q => .reduceProRataPerClass (steps q)

end TaxLaw.Disposition
