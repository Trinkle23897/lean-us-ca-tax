import TaxLaw.ProductionCarryYears
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives (Program Origin Production productionTest)

inductive ScheduleObstacle where
  | none | directorOrLeadDeathDisabilityOrDisfigurement
  | forceMajeure | terrorism | governmentSanction | other
  deriving DecidableEq,Repr,ToJson,FromJson
def preventedByListedCause (d : ScheduleObstacle) :=
  d != .none && d != .other

structure ScreenSchedule where
  publicDistributionAndGenreAllowed : Bool
  copyrightRegistered : Bool
  budgetWithQualifiedExpenditures : Nat
  startDaysAfterApproval : Nat
  completedWithinThirtyMonths : Bool
  directObstacle : ScheduleObstacle
  earlierSeasonWouldBar : Bool
  hiatusGreaterThan48Months : Bool
  noPreviousAllocation : Bool
  daysHereBP : Nat
  costsHereBP : Nat
  deriving Repr,ToJson,FromJson

def maximumDelay (p : Program) (x : ScreenSchedule) :=
   if (p==.third || p==.fourth) && x.budgetWithQualifiedExpenditures≥100000000 then 240 else 180

def reopenedSeason (p : Program) (x : ScreenSchedule) :=
  p==.fourth && x.hiatusGreaterThan48Months && x.noPreviousAllocation

def filmingSchedule (p : Program) (x : ScreenSchedule) :=
   let lateException := p != .first && preventedByListedCause x.directObstacle
   (maximumDelay p x,
    x.publicDistributionAndGenreAllowed && x.copyrightRegistered && x.completedWithinThirtyMonths &&
    x.daysHereBP≤10000 && x.costsHereBP≤10000 && (x.daysHereBP≥7500 || x.costsHereBP≥7500) &&
    x.startDaysAfterApproval>0 && (x.startDaysAfterApproval≤maximumDelay p x || lateException) &&
    (!x.earlierSeasonWouldBar || reopenedSeason p x))

theorem alternative_location_test (p : Program) (x : ScreenSchedule) (v : Nat × Bool) :
   some (filmingSchedule p x)=some v ↔
    v.1=maximumDelay p x ∧
    (v.2 ↔ x.publicDistributionAndGenreAllowed ∧ x.copyrightRegistered ∧ x.completedWithinThirtyMonths ∧
    max x.daysHereBP x.costsHereBP≤10000 ∧ 7500≤max x.daysHereBP x.costsHereBP ∧
    x.startDaysAfterApproval>0 ∧
    (x.startDaysAfterApproval>v.1 → p≠.first ∧ preventedByListedCause x.directObstacle) ∧
    (x.earlierSeasonWouldBar → p=.fourth ∧ x.hiatusGreaterThan48Months ∧ x.noPreviousAllocation)) := by
   obtain ⟨n,b⟩:=v
   simp only [filmingSchedule,Option.some.injEq,Prod.mk.injEq]
   rw [Bool.eq_iff_iff (b:=b)]
   simp [reopenedSeason,and_assoc];grind

structure FilmCategory where
   kind : Origin
   budgetPerFeatureOrEpisode : Nat
   publiclyTraded : Bool
   publicOwnershipBP : Nat
   lastSeasonOutsideBP : Nat
   allPriorSeasonsOutside : Bool
   qualifiesAtOriginalRelocation : Bool
   certifiedCreditPrimaryReason : Bool
   deriving Repr,ToJson,FromJson

def qualifyingRelocation (p : Program) (x : FilmCategory) :=
  x.certifiedCreditPrimaryReason && (x.allPriorSeasonsOutside ||
    (p==.second && x.lastSeasonOutsideBP==10000) ||
    ((p==.third || p==.fourth) && x.lastSeasonOutsideBP≥7500))

def typeQualified (p : Program) (x : FilmCategory) :=
  let budget := x.budgetPerFeatureOrEpisode
  x.publicOwnershipBP≤10000 && x.lastSeasonOutsideBP≤10000 &&
  match x.kind with
  | .feature => budget≥1000000 && (p != .first || budget≤75000000)
  | .independent => budget≥1000000 && (p != .first || budget≤10000000) &&
      !x.publiclyTraded && x.publicOwnershipBP≤(if p==.fourth then 3000 else 2500)
  | .firstRelocation => (p==.first || budget≥1000000) && qualifyingRelocation p x
  | .laterRelocation => (p==.first || budget≥1000000) && x.qualifiesAtOriginalRelocation

/-- The single-picture ceiling is given only for features and independent
    films. Series need the applicable per-season spending determination. -/
def pictureLimit (p : Program) : Origin → Option Nat
  | .feature => some (Incentives.projectCap p .feature)
  | .independent => some (Incentives.projectCap p .independent)
  | _ => none

def screenClass (p : Program) (x : FilmCategory) : Nat × Option Nat :=
  if typeQualified p x then (Incentives.filmBase p x.kind, pictureLimit p x.kind) else (0,none)

theorem film_category_and_vintage (p : Program) (x : FilmCategory) (v : Nat × Option Nat) :
    some (screenClass p x)=some v ↔
     (¬typeQualified p x ∧ v=(0,none)) ∨
     (typeQualified p x ∧ v.2=pictureLimit p x.kind ∧
      v.1=(if p=.fourth then (if x.kind=.firstRelocation then 40 else 35)
           else if x.kind=.feature ∨ (x.kind=.laterRelocation ∧ p≠.first) then 20 else 25)) := by
   cases v
   cases h : x.kind <;> simp [screenClass,Incentives.filmBase,h] <;> grind

def locationExample (lag : Nat) : ScreenSchedule :=
  ⟨true,true,100000000,lag,true,.none,false,false,false,7200,7500⟩
def producer (share : Nat) : FilmCategory :=
  ⟨.independent,10000000,false,share,0,false,false,false⟩
end TaxLaw.StateCreditLaw
