import TaxLaw.CoveredCalls

namespace TaxLaw.Disposition
open SourceReading Lean

inductive Instrument where
  | stock (activeAndRelated formedOrUsedToOffsetHolder : Bool)
  | currencyOrNonfunctionalDebtInterest (activeOrInterbankPresumptionStands : Bool)
  | otherPersonal (activelyTraded : Bool)

def personalProperty : Instrument → Bool
  | .stock a b => a || b
  | .currencyOrNonfunctionalDebtInterest a | .otherPersonal a => a

structure Positions where
  heldBySelfSpouseConsolidatedOrTaxedThroughEntity : Bool
  instruments : List Instrument
  substantialDiminution : Bool
  crossesIdentifiedBoundary : Bool
  marketedOffsetOrLowerCombinedMargin : Bool
  sameOrAlteredSimilarMaturityOrOtherPrescribed : Bool
  inverseValues : Bool
  rebutted : Bool

def presumed (s : Positions) :=
  s.marketedOffsetOrLowerCombinedMargin || (s.sameOrAlteredSimilarMaturityOrOtherPrescribed && s.inverseValues)
def offsets (s : Positions) := s.heldBySelfSpouseConsolidatedOrTaxedThroughEntity &&
  s.instruments.length ≥ 2 && s.instruments.all personalProperty && !s.crossesIdentifiedBoundary &&
  (s.substantialDiminution || (presumed s && !s.rebutted))

theorem rebutted_presumption (s : Positions) (rebut : s.rebutted = true)
    (yes : offsets s = true) : s.substantialDiminution = true := by
  simp [offsets,rebut] at yes; grind

structure Identification where
  recordedBeforeDayEndAndRegulatoryDeadline : Bool
  allOffsetPairsIdentified : Bool
  valueFloorWhereRequired : Bool
  inLargerStraddle : Bool
  deriving ToJson, FromJson, Repr

def identified (s : Identification) := s.recordedBeforeDayEndAndRegulatoryDeadline &&
  s.allOffsetPairsIdentified && s.valueFloorWhereRequired && !s.inLargerStraddle

structure Position where
  unrealizedOnLastBusinessDayOrRealizedUnrecognized : Nat
  valueWhenIdentified : Nat
  valueWhenDetermined : Nat
  fallbackWeight : Nat
  deriving ToJson, FromJson, Repr

structure LossYear where
  verifiedSubjectLossOneOffsetGroupNotHedgeNoOtherOverrides : Bool
  id : Identification
  totalLossIncludingUnidentifiedCarry : Nat
  positions : List Position
  fallbackReasonableConsistentVerified : Bool
  deriving ToJson, FromJson, Repr

structure LossTerms where
  availableNow : Nat
  succeedingYearSubjectToSameLimit : Nat
  denominator : Nat
  basisIncreaseNumerators : List Nat
  deriving ToJson, DecidableEq, Repr

def ordinaryLoss (loss unrecognizedGain : Nat) : LossTerms :=
  ⟨loss-unrecognizedGain,min loss unrecognizedGain,1,[]⟩

def asAdditions (loss : Nat) (weights : List Nat) : LossTerms :=
  ⟨0,0,weights.sum,weights.map (·*loss)⟩

def lossYear (x : LossYear) : Except String LossTerms := do
  if !x.verifiedSubjectLossOneOffsetGroupNotHedgeNoOtherOverrides || x.positions.isEmpty then
    throw "Verify offsetting positions, hedge, §1256, order, time and §1092 applicability"
  let lost := x.totalLossIncludingUnidentifiedCarry
  if !(identified x.id) then
    return ordinaryLoss lost (x.positions.map (·.unrealizedOnLastBusinessDayOrRealizedUnrecognized)).sum
  let up := x.positions.map (fun p => p.valueWhenDetermined - p.valueWhenIdentified)
  if up.sum > 0 then return asAdditions lost up
  let back := x.positions.map (·.fallbackWeight)
  if !x.fallbackReasonableConsistentVerified || back.sum == 0 then
    throw "Need a verified reasonable and consistent basis allocation when all increments are zero"
  return asAdditions lost back

theorem unidentified_carry (loss gain : Nat) :
    let x := ordinaryLoss loss gain
    x.availableNow + x.succeedingYearSubjectToSameLimit = loss ∧
    (x.availableNow = 0 ↔ loss ≤ gain) := by unfold ordinaryLoss; dsimp; omega

theorem identified_basis_once (weights : List Nat) (loss : Nat) :
    let a := asAdditions loss weights
    a.availableNow + a.succeedingYearSubjectToSameLimit = 0 ∧
    a.basisIncreaseNumerators.sum = a.denominator*loss := by
  unfold asAdditions; dsimp
  refine ⟨rfl,?_⟩
  induction weights with
  | nil => simp
  | cons v vs h => simp only [List.map_cons,List.sum_cons,h,Nat.add_mul]

theorem allocation_balance (x : LossYear) (y : LossTerms) (h : lossYear x = .ok y) :
    0 < y.denominator ∧
    (y.availableNow + y.succeedingYearSubjectToSameLimit)*y.denominator + y.basisIncreaseNumerators.sum =
      y.denominator*x.totalLossIncludingUnidentifiedCarry := by
  simp only [lossYear] at h
  split at h
  · cases h
  · split at h
    · cases h
      simp [ordinaryLoss]
    · split at h
      · cases h
        rw [(identified_basis_once _ _).1,(identified_basis_once _ _).2]
        simp [asAdditions]; assumption
      · split at h
        · cases h
        · cases h
          rw [(identified_basis_once _ _).1,(identified_basis_once _ _).2]
          simp_all [asAdditions]; omega

structure Straddle where
  positions : Positions
  hedging1256eAfterAffiliatedRule : Bool
  coveredCallExclusionAppliesForLoss : Bool
  all1256 : Bool
  year : LossYear

def appliesToStraddle (s : Straddle) :=
  offsets s.positions && !s.hedging1256eAfterAffiliatedRule && !s.coveredCallExclusionAppliesForLoss &&
    (!s.all1256 || identified s.year.id)

inductive RiskQuestion where
  | positions (x : Positions)
  | calls (x : Call)
  | disclose (nonExemptLossInYear identified inventoryBusinessOrHedge : Bool) (unrecognized : Nat)
  | deliver (wouldTerminateAtLoss : Bool) (positionFMV propertyFMV : Nat)
  | accountCaps (pre1256AnnualNet : Int)
  | loss (s : Straddle)
inductive RiskResult where
  | liable (yes : Bool)
  | call (result : Option CallResult)
  | disclose (amount : Option Nat)
  | terminateAndSell (prices : Option (Nat × Nat))
  | maxLongGainOrShortLossTenths (amount : Nat)
  | allocation (effect : Option LossTerms)

def riskAnswer : RiskQuestion → RiskResult
  | .positions q => .liable (offsets q)
  | .calls c => .call (optionTerms c)
  | .disclose loss listed no g => .disclose (if loss && !listed && !no && g > 0 then some g else none)
  | .deliver loss i p => .terminateAndSell (if loss then some (i,p) else none)
  | .accountCaps n => .maxLongGainOrShortLossTenths (5*n.toNat + 4*(-n).toNat)
  | .loss s => if appliesToStraddle s then .allocation (lossYear s.year).toOption else .liable false

def straddles : Article "US:1092" := ⟨direct (fun _ => true) riskAnswer⟩

inductive WashOrStraddle where
  | wash (w : Assets.Wash)
  | risk (s : RiskQuestion)
inductive CompanyTrade where
  | wash (terms : Option (Nat × Nat × Option Nat × String))
  | risk (terms : RiskResult)
def recognizeBoth : Article "CA:24998" := ⟨direct (fun _ : WashOrStraddle => true)
  (fun q => match q with
    | .wash w => CompanyTrade.wash (if Assets.washMatches w && !w.dealerOrdinary then some (Assets.washTerms w) else none)
    | .risk s => .risk (riskAnswer s))⟩

def straddleExample (i : Nat) : LossYear :=
  let up := if i == 2 then 0 else 2000
  ⟨true,⟨i != 0,true,true,false⟩,12000,[⟨3000,7000,7000+up,1⟩,⟨6000,8000,8000+2*up,1⟩],i == 2⟩

end TaxLaw.Disposition
