import TaxLaw.FuelCredit

namespace TaxLaw.Production
open SourceReading Lean
open California (Date)

inductive Elect where
  | oldOutput | oldInvestment | cleanOutput | cleanInvestment
  deriving Repr, ToJson, FromJson, DecidableEq

inductive CommunityAward where
  | noAward | ten | twenty
  deriving Repr, ToJson, FromJson, DecidableEq
def extraPoints : CommunityAward → Nat
  | .noAward => 0
  | .ten => 10
  | .twenty => 20

/-- One solar facility commissioned in 2025. Qualified kWh are
    net and must be independently verified as eligible. -/
structure Generator where
  election : Elect
  began : Date
  inService : Date
  soldUnrelatedKwh : Nat
  usedOrStoredSeparatelyMeteredKwh : Nat
  investmentBasis : Nat
  netWattsAC : Nat
  meetsLabor : Bool
  domesticCertified : Bool
  energyRegion : Bool
  lowIncome : CommunityAward
  priorOrCurrentConflictingCredit : Bool
  qualifiesBothPathsExceptDateNoSpecialLimits : Bool
  deriving Repr, FromJson, ToJson

def generatorTest (q : Generator) :=
  q.began.valid && q.inService.valid2025 && q.began.stamp ≤ q.inService.stamp &&
    q.netWattsAC > 0 && q.qualifiesBothPathsExceptDateNoSpecialLimits &&
    (q.lowIncome == .noAward || q.netWattsAC < 5000000)

def alternative (q : Generator) :=
  q.netWattsAC < 1000000 || q.began.stamp < 20230129 || q.meetsLabor
def multiplied (q : Generator) := if alternative q then 5 else 1
def bonuses (q : Generator) := (if q.domesticCertified then 1 else 0)+(if q.energyRegion then 1 else 0)
def canClaim (p : Elect) (x : Generator) :=
  generatorTest x && p == x.election && !x.priorOrCurrentConflictingCredit &&
    ((p != .oldOutput && p != .oldInvestment) || x.began.year < 2025)

def creditOutput (x : Generator) :=
  let count := x.soldUnrelatedKwh +
    (if x.election == .cleanOutput then x.usedOrStoredSeparatelyMeteredKwh else 0)
  DRD.ratio (6*multiplied x*(10+bonuses x)) 10000 count
def points (x : Generator) :=
  multiplied x*(6+2*bonuses x)+extraPoints x.lowIncome
def projectPrice (x : Generator) := DRD.ratio (points x) 100 x.investmentBasis
def productionClaim (p : Elect) :=
  direct (canClaim p) (fun x => (creditOutput x,10,"rate for 2025 only"))
def investmentClaim (p : Elect) :=
  direct (canClaim p) (fun x => let n := projectPrice x; (n,Incentives.basisPart true n))

def oldKwh : Article "US:45" := ⟨productionClaim .oldOutput⟩
def newKwh : Article "US:45Y" := ⟨productionClaim .cleanOutput⟩
def oldAsset : Article "US:48" := ⟨investmentClaim .oldInvestment⟩
def newAsset : Article "US:48E" := ⟨investmentClaim .cleanInvestment⟩

theorem single_project (x : Generator) (a b : Elect) (on : canClaim a x)
    (other : canClaim b x) : a = b := by
  simp only [canClaim,Bool.and_eq_true,beq_iff_eq] at on other
  exact on.1.1.2.trans other.1.1.2.symm

structure PowerAward where
  eligible : Bool
  multiplier : Nat
  production : Nat
  investmentPct : Option Nat
  firstYearInvestment : Nat
  basisAfter : Nat
  deriving Repr, DecidableEq, ToJson

def electricity (q : Generator) : Except String PowerAward := do
  if !generatorTest q then
    throw "Review single US solar project, commencement, 2025 service, wage rules, ownership, zero emissions, metering, allocation, no debt or elective pay"
  if !canClaim q.election q then return ⟨false,0,0,none,0,q.investmentBasis⟩
  match q.election with
  | .oldOutput | .cleanOutput =>
    return ⟨true,multiplied q,creditOutput q,none,0,q.investmentBasis⟩
  | _ =>
    let n := projectPrice q
    return ⟨true,multiplied q,0,some (points q),n,q.investmentBasis-Incentives.basisPart true n⟩

def sun (watts : Nat) (what : Elect) (labor := false) : Generator :=
  ⟨what,⟨2025,2,1⟩,⟨2025,10,1⟩,300000,10000,900000,watts,labor,true,true,.noAward,false,true⟩

theorem one_megawatt :
    creditOutput (sun 999999 .cleanOutput) = 11160 ∧
    creditOutput (sun 1000000 .cleanOutput) = 2232 ∧
    points (sun 999999 .cleanInvestment) = 50 ∧
    points (sun 1000000 .cleanInvestment) = 10 ∧
    !canClaim .oldInvestment (sun 999999 .oldInvestment) := by decide +kernel

structure Nuclear where
  advanced : Bool
  qualifyingPeriodOwnershipAndUnrelatedSale : Bool
  kwh : Nat
  allocatedMW : Nat
  nameplateMW : Nat
  saleReferenceExcessInMills : Nat
  grossAfterSpecialRules : Nat
  prevailing : Bool

def advancedPrice (x : Nuclear) :=
  let basic := DRD.ratio (18*min x.allocatedMW x.nameplateMW) (1000*x.nameplateMW) x.kwh
  let phase := DRD.ratio (30-x.saleReferenceExcessInMills) 30 basic
  min (125000*x.allocatedMW) phase

def emissionFree (p : Nuclear) :=
  let excess := 1000*p.grossAfterSpecialRules-26*p.kwh
  let net := 300*p.kwh-16*excess
  DRD.ratio (if p.prevailing then 5 else 1) 100000 net
def nuclearNew : Article "US:45J" :=
  ⟨direct (fun x => x.advanced && x.qualifyingPeriodOwnershipAndUnrelatedSale &&
       0 < x.nameplateMW && x.allocatedMW ≤ 6000) advancedPrice⟩
def nuclearLegacy : Article "US:45U" :=
  ⟨direct (fun x => !x.advanced && x.qualifyingPeriodOwnershipAndUnrelatedSale) emissionFree⟩

structure Hydrogen where
  emissionsThousandths : Nat
  creditableKg : Nat
  wageQualification : Bool
  eligibleDuringTenYearVerifiedByIndependentParty : Bool
  carbonOrInvestmentCredit : Bool

def hydrogenMills (intensity : Nat) :=
  if intensity < 450 then 637 else if intensity < 1500 then 213 else
  if intensity < 2500 then 159 else if intensity ≤ 4000 then 127 else 0

def hydrogenProject : Article "US:45V" :=
  ⟨direct (fun x : Hydrogen => x.eligibleDuringTenYearVerifiedByIndependentParty &&
      !x.carbonOrInvestmentCredit)
    (fun x => DRD.ratio (hydrogenMills x.emissionsThousandths*(if x.wageQualification then 5 else 1))
       1000 x.creditableKg)⟩

theorem too_intense (m : Nat) : hydrogenMills m = 0 ↔ 4000 < m := by
  unfold hydrogenMills; repeat' split
  all_goals omega

inductive Facility where
  | air | power (meets75PctDesign : Bool) | other
  deriving DecidableEq, Repr, FromJson, ToJson
def enough (n : Nat) : Facility → Bool
  | .air => decide (1000 ≤ n)
  | .power b => b && 18750 ≤ n
  | .other => decide (12500 ≤ n)

structure Carbon where
  plant : Facility
  putIntoService : Date
  storedNotRecoveryOrUse : Bool
  tonnesCaptured : Nat
  creditableTons : Nat
  advancedWage : Bool
  periodUseMeasurementAndVerificationConfirmed : Bool
  deriving Repr, FromJson, ToJson
def perTon (x : Carbon) :=
  let high := x.storedNotRecoveryOrUse || x.putIntoService.stamp > 20250704
  let unit := if x.plant == .air then (if high then 36 else 26) else if high then 17 else 12
  unit*(if x.advancedWage then 5 else 1)
def capture (x : Carbon) :=
  if enough x.tonnesCaptured x.plant then x.creditableTons*perTon x else 0
def modernOnly (s : Carbon) :=
  s.putIntoService.valid2025 && s.periodUseMeasurementAndVerificationConfirmed &&
    s.creditableTons ≤ s.tonnesCaptured
def storage : Article "US:45Q" := ⟨direct modernOnly capture⟩
theorem new_equipment_rate (q : Carbon) (after : q.putIntoService.stamp > 20250704) :
    perTon {q with storedNotRecoveryOrUse := true} =
      perTon {q with storedNotRecoveryOrUse := false} := by simp [perTon,after]

end TaxLaw.Production
