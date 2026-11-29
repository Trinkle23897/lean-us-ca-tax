import TaxLaw.Home
import TaxLaw.SourceReading

namespace TaxLaw.DwellingSale
open SourceReading TaxCode.Individual

inductive Duty where
  | uniformed | foreignService | intelligence | peaceCorpsEmployee | peaceCorpsVolunteer | other
  deriving DecidableEq

/-- One connected block within the otherwise running period. -/
structure Call where
  serviceByIndividualOrSpouse : Duty
  outsideUS : Bool
  daysOrdered : Nat
  indefinite : Bool
  stationMiles : Nat
  requiredGovernmentQuarters : Bool
  eligibleMonths : Nat
  activeElection : Bool
  electionOnOtherProperty : Bool

def extended (x : Call) :=
  (x.indefinite || x.daysOrdered > 90) &&
    (x.stationMiles ≥ 50 || x.requiredGovernmentQuarters)
def eligible (x : Call) :=
  x.activeElection && !x.electionOnOtherProperty && match x.serviceByIndividualOrSpouse with
    | .peaceCorpsVolunteer => x.outsideUS
    | .peaceCorpsEmployee => x.outsideUS && extended x
    | .other => false
    | _ => extended x

def months (x : Call) := 60 + if eligible x then min x.eligibleMonths 120 else 0

theorem duration_bound (x : Call) : 60 ≤ months x ∧ months x ≤ 180 := by
  unfold months; split <;> omega

theorem no_separate_extension (x : Call) (h : x.activeElection = false) : months x = 60 :=
  by simp [months,eligible,h]

inductive Tacking
  | section1041Transfer | formerOrCurrentSpouseUseUnderInstrumentWhileOwned
  | convertedWith1033bBasis | deceasedSpouseWhileNowUnmarried | coopStockAndApartment

def tack (q : Tacking) (ownership use : Nat) : Nat × Nat :=
  match q with
  | .section1041Transfer => (ownership,0)
  | .formerOrCurrentSpouseUseUnderInstrumentWhileOwned => (0,use)
  | _ => (ownership,use)

inductive Request where
  | completeSale (sale : Home.Sale) (federalFiling : Filing)
  | lookback (x : Call)
  | qualifyingPeriods (q : Tacking) (owned used : Nat)
  | amountRealized1033 (before : Nat) (excluded121 : Nat)
  | remainder (election related267or707 previouslySoldInterestWithExclusion : Bool)
  | stateReturnProhibited18521 (federalJoint : Bool)

inductive Finding where
  | sale (x : Home.Taxed)
  | monthsInLookback (n : Nat)
  | countPeriodsForTest (ownUse : Nat × Nat)
  | involuntaryAsSaleRealizedFor1033 (n : Nat)
  | remainderElectionPermittedAndOtherInterestsBarred (allowed : Bool)
  | stateJointConditionSatisfiedSubjectToSingleCap (allowed : Bool)

def supports (ca : Bool) : Request → Bool
  | .completeSale s f => (Home.validate s f).toOption.isSome
  | .amountRealized1033 a b => b ≤ a
  | .stateReturnProhibited18521 _ => ca
  | _ => true

def rule (ca : Bool) : Request → Finding
  | .completeSale s _ => .sale (Home.compute s ca)
  | .lookback x => .monthsInLookback (months x)
  | .qualifyingPeriods q a b => .countPeriodsForTest (tack q a b)
  | .amountRealized1033 a b => .involuntaryAsSaleRealizedFor1033 (a-b)
  | .remainder e r p => .remainderElectionPermittedAndOtherInterestsBarred (e && !r && !p)
  | .stateReturnProhibited18521 f => .stateJointConditionSatisfiedSubjectToSingleCap (ca && f)

theorem return_uses_sale (s : Home.Sale) (f : Filing) (ca : Bool) :
    rule ca (.completeSale s f) = .sale (Home.compute s ca) := rfl

def residence : Article "US:121" := ⟨direct (supports false) (rule false)⟩
def residenceCA : Article "CA:17152" := ⟨direct (supports true) (rule true)⟩

end TaxLaw.DwellingSale
