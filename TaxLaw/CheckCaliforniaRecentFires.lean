import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia.Recent
open Lean StatutoryCheck

open California (Date)
open Procedure (months)

inductive Fire where
  | palisades | eaton | hurst | lidia | sunset | woodley | mountain | franklin | other
  deriving DecidableEq, Repr, ToJson, FromJson

def disasterYear : Fire → Nat
  | .franklin | .mountain => 2024
  | .other => 0
  | _ => 2025

structure Burn where
  fire : Fire
  emergencyProclaimedForFire : Bool
  disaster : Date
  ordinanceCoversPropertyAndDamage : Bool
  withoutFault : Bool
  localDeadline : Option Date
  realAndPersonalBeforeDollars : Nat
  otherPersonaltyAfterDollars : Nat
  realAtDamageDollars : Nat
  preFireImprovementsDollars : Nat
  physicalDamageToImprovementsDollars : Nat
  sameSiteAndComparable : Bool
  originalOwner : Bool
  determinationFiscalYearStart : Nat
  deriving Repr, ToJson, FromJson

structure Windows where
  section170ApplicationEndStamp : Option Nat
  section170MeetsDamageFloor : Bool
  section171_5January2025RealValue : Option Nat
  section70_5ExtendedReconstructionEnd : Option Date
  deriving Repr, DecidableEq, ToJson

def covered (x : Burn) :=
  x.fire != .other && x.emergencyProclaimedForFire && x.disaster.year == disasterYear x.fire

def qualifiedForDelay (x : Burn) :=
  x.disaster.stamp ≥ 20241101 && x.disaster.stamp < 20250201 &&
    x.physicalDamageToImprovementsDollars*2 > x.preFireImprovementsDollars &&
    x.sameSiteAndComparable && x.originalOwner && x.determinationFiscalYearStart ≥ 2025

def longerReconstruction (x : Burn) : Prop :=
  x.determinationFiscalYearStart > 2024 ∧ x.originalOwner ∧ x.sameSiteAndComparable ∧
  x.preFireImprovementsDollars < 2*x.physicalDamageToImprovementsDollars ∧
  20241101 ≤ x.disaster.stamp ∧ x.disaster.stamp < 20250201

theorem reconstruction_agrees (x : Burn) : qualifiedForDelay x ↔ longerReconstruction x := by
  simp [qualifiedForDelay,longerReconstruction]; grind

def windowFacts (x : Burn) : Windows :=
  let endDate := (months x.disaster 24).stamp
  let meets := x.realAndPersonalBeforeDollars - (x.realAtDamageDollars+x.otherPersonaltyAfterDollars) ≥ 10000
  let ordinary := x.ordinanceCoversPropertyAndDamage && x.withoutFault
  ⟨if ordinary then some (max endDate ((x.localDeadline.map Date.stamp).getD 0)) else none,
   decide meets,
   if x.disaster.year == 2025 && meets && !ordinary then some x.realAtDamageDollars else none,
   if qualifiedForDelay x then some (months x.disaster 96) else none⟩

def damageThreshold (x : Burn) : Prop :=
  10000+x.otherPersonaltyAfterDollars+x.realAtDamageDollars ≤ x.realAndPersonalBeforeDollars

def statutoryWindow (x : Burn) (v : Windows) : Prop :=
  v.section170ApplicationEndStamp =
    (if x.withoutFault ∧ x.ordinanceCoversPropertyAndDamage
     then some (max ((x.localDeadline.map Date.stamp).getD 0) (months x.disaster 24).stamp) else none) ∧
  (v.section170MeetsDamageFloor ↔ damageThreshold x) ∧
  (∀ n, v.section171_5January2025RealValue = some n ↔
    n = x.realAtDamageDollars ∧ damageThreshold x ∧ x.disaster.year = 2025 ∧
    (¬x.withoutFault ∨ ¬x.ordinanceCoversPropertyAndDamage)) ∧
  (∀ d, v.section70_5ExtendedReconstructionEnd = some d ↔
    d = months x.disaster (12*(5+3)) ∧ longerReconstruction x)

theorem windows_agree (x : Burn) (v : Windows) :
    windowFacts x = v ↔ statutoryWindow x v := by
  rcases v with ⟨a,m,n,d⟩
  simp only [windowFacts,statutoryWindow,Windows.mk.injEq]
  rw [bool_equivalence _ m,option_iff_some _ n,option_iff_some _ d]
  have h : x.realAndPersonalBeforeDollars - (x.realAtDamageDollars+x.otherPersonaltyAfterDollars) ≥ 10000 ↔
      damageThreshold x := by unfold damageThreshold; omega
  simp [h,←reconstruction_agrees,Nat.max_comm]; grind

def burnCheck (x : Burn) :=
  x.disaster.valid && x.localDeadline.all (·.valid) &&
    x.physicalDamageToImprovementsDollars ≤ x.preFireImprovementsDollars &&
    x.preFireImprovementsDollars ≤ x.realAndPersonalBeforeDollars

def burnRun (x : Burn) :=
  recordWhen (covered x) (burnCheck x) "Reconcile damage, the fire date and local deadline." (windowFacts x)

def burnLaw (x : Burn) :=
  recordLaw (x.emergencyProclaimedForFire ∧ disasterYear x.fire = x.disaster.year ∧ x.fire ≠ .other)
    (burnCheck x) "Reconcile damage, the fire date and local deadline." (statutoryWindow x)

theorem burn_agrees (x : Burn) (y : Outcome Windows) :
    burnRun x = y ↔ burnLaw x y := by
  apply record_agrees
  · simp [covered]; grind
  · rfl
  · exact windows_agree x

def fireHouse : Burn := ⟨.eaton,true,⟨2025,1,8⟩,true,true,none,580000,4000,350000,200000,180000,true,true,2025⟩
def propertyFire (ordinance : Bool) : Rule :=
  rule burnLaw burnRun burn_agrees {fireHouse with ordinanceCoversPropertyAndDamage := ordinance}

theorem extension_is_strict :
    qualifiedForDelay {fireHouse with physicalDamageToImprovementsDollars := 100000} = false ∧
    qualifiedForDelay {fireHouse with physicalDamageToImprovementsDollars := 100001} = true ∧
    qualifiedForDelay {fireHouse with disaster := ⟨2025,2,1⟩} = false := by decide +kernel

structure Rebuilding where
  fire : Fire
  emergencyProclaimed : Bool
  disasterYearNumber : Nat
  changedOwnersSinceDisaster : Bool
  lienYear : Nat
  chapterExemptionIn2025 : Bool
  exemptUseDisplacedByFire : Bool
  viablePlansDocumented : Bool
  progressEvidenceWithAnnualFilings : Bool
  demonstratedReconstructionBegunYear : Option Nat
  disabledQualifiedVeteran : Bool
  previouslyPrincipalDwelling : Bool
  completelyDestroyed : Bool
  intendsRebuildAndOccupy : Bool
  increasedIncomeTestedExemption : Bool
  requiredVeteranAnnualFilingsCurrent : Bool
  deriving Repr, ToJson, FromJson

def rebuildRun (veteran : Bool) (x : Rebuilding) : Outcome Bool :=
  let common := x.emergencyProclaimed && !x.changedOwnersSinceDisaster &&
    x.lienYear ≥ 2025 && x.lienYear ≥ x.disasterYearNumber
  let home := x.disabledQualifiedVeteran && x.previouslyPrincipalDwelling && x.completelyDestroyed &&
    x.intendsRebuildAndOccupy && (!x.increasedIncomeTestedExemption || x.requiredVeteranAnnualFilingsCurrent)
  let use := x.fire != .other && x.disasterYearNumber == disasterYear x.fire &&
    x.chapterExemptionIn2025 && x.exemptUseDisplacedByFire && x.lienYear ≤ 2033 &&
    x.viablePlansDocumented && x.progressEvidenceWithAnnualFilings
  recordWhen (common && (if veteran then home else use))
    (veteran || x.demonstratedReconstructionBegunYear.any (· ≥ x.disasterYearNumber))
    "Document beginning reconstruction for the former exempt purpose by December 31, 2033."
    (veteran || x.demonstratedReconstructionBegunYear.any (· ≤ 2033))

def rebuildLaw (v : Bool) (x : Rebuilding) :=
  recordLaw (2025 ≤ x.lienYear ∧ x.disasterYearNumber ≤ x.lienYear ∧
    ¬x.changedOwnersSinceDisaster ∧ x.emergencyProclaimed ∧
    (if v then (x.increasedIncomeTestedExemption → x.requiredVeteranAnnualFilingsCurrent) ∧
      x.intendsRebuildAndOccupy ∧ x.completelyDestroyed ∧ x.previouslyPrincipalDwelling ∧ x.disabledQualifiedVeteran
     else x.progressEvidenceWithAnnualFilings ∧ x.viablePlansDocumented ∧ x.lienYear < 2034 ∧
      x.exemptUseDisplacedByFire ∧ x.chapterExemptionIn2025 ∧ disasterYear x.fire = x.disasterYearNumber ∧
      x.fire ≠ .other))
    (v ∨ ∃ n, x.demonstratedReconstructionBegunYear = some n ∧ x.disasterYearNumber ≤ n)
    "Document beginning reconstruction for the former exempt purpose by December 31, 2033."
    (fun (met : Bool) => met ↔ v ∨ ∃ n, x.demonstratedReconstructionBegunYear = some n ∧ n < 2034)

theorem rebuild_agrees (v : Bool) (x : Rebuilding) (y : Outcome Bool) :
    rebuildRun v x = y ↔ rebuildLaw v x y := by
  apply record_agrees
  · cases v <;> simp <;> grind
  · cases x.demonstratedReconstructionBegunYear <;> simp
  · intro b; rw [bool_equivalence]
    cases x.demonstratedReconstructionBegunYear <;> simp; grind

def rebuilding (v : Bool) : Rule := rule (rebuildLaw v) (rebuildRun v) (rebuild_agrees v)
  ⟨.eaton,true,2025,false,2026,true,true,true,true,some 2025,true,true,true,true,false,false⟩

end TaxLaw.CheckCalifornia.Recent
