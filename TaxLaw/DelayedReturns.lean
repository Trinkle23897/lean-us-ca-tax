import TaxLaw.ReturnDates
import TaxLaw.UseOnReturn
import TaxLaw.FiduciaryDuty
import TaxLaw.GroupReturn
import TaxLaw.SpousalRelief

namespace TaxLaw.Returns
open California SourceReading Lean

-- "through" marks the end of the disregarded period, NOT the
-- filing deadline. Days otherwise remaining depend on the act.
structure AbroadService where
  forcesAuxiliaryOrMerchantMarine : Bool
  beyond50StatesAndDC : Bool
  memberOrSpouse : Bool
  coveredReturnPaymentOrListedStep : Bool
  withheldAtSourceReturnOrPayment : Bool
  returned : Option Date

def coveredService (x : AbroadService) :=
  x.forcesAuxiliaryOrMerchantMarine && x.beyond50StatesAndDC && x.memberOrSpouse &&
    x.coveredReturnPaymentOrListedStep && !x.withheldAtSourceReturnOrPayment
def abroad : Article "CA:18570" := ⟨direct coveredService
  (fun x => ("Automatic, free from penalties and interest",x.returned.map (Statute.plusDays 180)))⟩

structure Service where
  combatSupportContingencyOrDesertShield : Bool
  spouse : Bool
  moreThanTwoYearsAfterCombatEnd : Bool
  vietnam : Bool
  coveredAct : Bool
  overpaymentInterestAmount : Bool
  jeopardyOrUnascertainedGovernmentAction : Bool
  collectionStatute6502 : Bool
  first : Date
  lastIncludingMissing : Date
  -- Single continuous hospital period outside or inside the US.
  -- Split or successive hospital episodes need a separate calculation.
  hospitalEnd : Option Date
  insideUS : Bool
  hospitalBegin : Date

def coveredCombat (x : Service) :=
  x.combatSupportContingencyOrDesertShield && x.coveredAct &&
    !(x.spouse && x.moreThanTwoYearsAfterCombatEnd && !x.vietnam) && !x.overpaymentInterestAmount

def lastCombat (x : Service) : Date :=
  match x.hospitalEnd with
  | none => x.lastIncludingMissing
  | some d =>
    if x.collectionStatute6502 || (x.spouse && x.insideUS) then x.lastIncludingMissing
    else
      let five := Procedure.months x.hospitalBegin 60
      let stop := if x.insideUS && d.stamp > five.stamp then five else d
      if stop.stamp < x.lastIncludingMissing.stamp then x.lastIncludingMissing else stop

def combatWindow (x : Service) :=
  (x.first,Statute.plusDays 180 (lastCombat x),x.jeopardyOrUnascertainedGovernmentAction)
def service : Article "US:7508" := ⟨direct coveredCombat combatWindow⟩
def adoptService : Article "CA:18571" := ⟨direct coveredCombat
  (fun x => (combatWindow x,"Use local jeopardy assessment and lien provisions"))⟩

theorem spouse_domestic_hospital (x : Service) (sp : x.spouse) (inside : x.insideUS) :
    lastCombat x = x.lastIncludingMissing := by unfold lastCombat; split <;> simp [sp,inside]

-- P.L. 119-29 §§2(b),(c) and P.L. 119-64 §2(a). Run once
-- per declaration. Do not add overlapping relief periods together.
def extraDays (declaration : Date) := if declaration.stamp > 20250724 then 120 else 60
inductive DisasterAreaStatus where
  | home | principalNonEmployeeBusiness | reliefWorker | records
  | killedOrInjuredVisitor | eligibleSpouse (joint : Bool) | none

def personCovered : DisasterAreaStatus → Bool
  | .none => false | .eligibleSpouse j => j | _ => true

structure Declared where
  declaration : Date
  earliestIncident : Date
  qualifiedMajorAreaWith408 : Bool
  person : DisasterAreaStatus
  act7508a1ThroughF : Bool
  coveredPlanAndSpecifiedAction : Bool
  affectedByDisasterFireTerrorOrMilitary : Bool
  qualifiedStateDeclarationWrittenRequestConsultedFEMA : Bool
  disregardedForFiling : Bool
  claimFiled : Date

def mandatory (d : Declared) :=
  d.qualifiedMajorAreaWith408 && ((personCovered d.person && d.act7508a1ThroughF) ||
    d.coveredPlanAndSpecifiedAction)

def untilDay (i t : Date) :=
  Statute.plusDays (extraDays t) (if i.stamp ≤ t.stamp then t else i)

def mayExtendYear (x : Declared) := x.affectedByDisasterFireTerrorOrMilitary ||
  (x.qualifiedStateDeclarationWrittenRequestConsultedFEMA && x.declaration.stamp > 20250724)

structure DisasterPeriods where
  mandatoryRange : Option (Date × Date)
  secretaryMaySpecifyUpToOneYear : Bool
  extendedLookback6511b2A : Bool

def disasterPeriods (x : Declared) : DisasterPeriods :=
  ⟨if mandatory x then some (x.earliestIncident,untilDay x.earliestIncident x.declaration) else none,
   mayExtendYear x,x.disregardedForFiling && x.claimFiled.stamp > 20251226⟩
def disaster : Article "US:7508A" := ⟨direct (fun x : Declared =>
  x.declaration.valid && x.declaration.year ≥ 2025 && x.earliestIncident.valid) disasterPeriods⟩

theorem mandatory_change :
    extraDays ⟨2025,7,24⟩ = 60 ∧ extraDays ⟨2025,7,25⟩ = 120 := by decide +kernel

inductive Evidence18572 where
  | none | femaApproved | sbaAward | professionalDeclaredRecordsDestroyed
  | policeTheftLooting | insuranceClaim | documentedReliefFromQualifiedOrganization
  deriving DecidableEq

structure Impacted where
  coveredAndDirectorDetermination : Bool
  stateEnd : Date
  federalEnd : Date
  missedReturnOrPayment : Bool
  requestedProperly : Bool
  ftbRequestsSupport : Bool
  evidence : Evidence18572

def additional (x : Impacted) : Option (Date × Date) :=
  if x.coveredAndDirectorDetermination && x.stateEnd.stamp < x.federalEnd.stamp &&
    x.missedReturnOrPayment && x.requestedProperly &&
    (!x.ftbRequestsSupport || x.evidence != .none) then some (x.stateEnd,x.federalEnd) else none

def wildfireDeadlines : Article "CA:18572" := ⟨direct Impacted.coveredAndDirectorDetermination
  (fun x => (x.stateEnd,additional x))⟩

theorem requires_request (x : Impacted) (r : Date × Date) (h : additional x = some r) :
    x.requestedProperly = true ∧ x.coveredAndDirectorDetermination = true ∧
    (x.ftbRequestsSupport = true → x.evidence ≠ .none) := by
  unfold additional at h; split at h <;> simp_all; grind

end TaxLaw.Returns
