import TaxLaw.AfterContractRecovery
namespace TaxLaw.ProtectedLaw
open Lean
open Uniform
set_option synthInstance.maxSize 8192
set_option maxRecDepth 100000
theorem single_dollar :
 sailorNet 0=some (0,25001,0,19067,7380,26447) ∧
 sailorNet 1=some (1,25000,20000,19067,5521,24588) := by decide +kernel

def extensionArea (x : Hazard) := if designated x then some x.sectionOr2a3 else none
theorem outside_station (x : Hazard) (v : Nat) :
 extensionArea x=some v ↔ x.entitledAt19960320 ∧ x.stillInPayPeriod ∧ v=x.sectionOr2a3 ∧
   ((x.bosniaCroatiaMacedonia ∧ v∈[2,112,692,7508]) ∨ (v=7508 ∧ x.overseasJointEndeavorAwayFromStation)) := by
 simp [extensionArea,designated];grind

def paidMonth (x : Uniform.Combat) :=
 if x.month.valid && x.month.day == 1 && (zoneMonth x || x.qualifiedMissingStatusNotUnauthorized)
 then some (combatPay x) else none
theorem enlisted_or_capped (x : Uniform.Combat) (v : Nat) :
 paidMonth x=some v ↔ x.month.valid ∧ x.month.day=1 ∧
 (x.qualifiedMissingStatusNotUnauthorized ∨ x.enteredDesignatedZoneDuringActivePeriod ∨
  (x.hospitalizedFromZoneService ∧ (x.vietnam → x.month.stamp≤19780131) ∧
      ∀ d, x.conflictEnded=some d → x.month.stamp≤(ISO.afterMonths d 24).stamp)) ∧
 v=(if x.qualifiedMissingStatusNotUnauthorized ∨ x.rank≠.commissioned then x.activePay
    else min (x.highestBasicPay+x.authorizedSpecialPay) x.activePay) := by
 cases h : x.conflictEnded <;> simp [paidMonth,zoneMonth,combatPay,officerLimit,Uniform.maximum,h] <;> grind

structure ExecutiveOrder where
 coversPresentOrEarlierProvision : Bool
 inDesignatedArea : Bool
 firstDay : Nat
 lastDay? : Option Nat
 oneServiceDay : Nat
 deriving Repr,ToJson,FromJson
def activeDay (x : ExecutiveOrder) :=
 x.coversPresentOrEarlierProvision && x.inDesignatedArea && x.oneServiceDay≥x.firstDay &&
 x.lastDay?.all (· ≥ x.oneServiceDay)
theorem two_inclusive_days (x : ExecutiveOrder) (v : Bool) :
 some (activeDay x)=some v ↔ (v ↔ x.inDesignatedArea ∧ x.coversPresentOrEarlierProvision ∧
   x.firstDay≤x.oneServiceDay ∧ ∀ d, x.lastDay?=some d → d≥x.oneServiceDay) := by
 cases h : x.lastDay? <;> simp [activeDay,h,ExclusionLaw.sameAnswer v] <;> grind

structure Missing where
 activeServicePayForMonthExPension : Nat
 armedForcesAnd551Missing : Bool
 officialUnauthorizedAbsence552c : Bool
 civilEmployeeActiveAndMissing5561 : Bool
 serviceJustBeforeInVietnamOrDirectSupportInSoutheastAsia : Bool
 missingDayInPayMonth : Nat
 vietnamExecutiveOrderLastDay : Nat
 deriving Repr,ToJson,FromJson
def absentPay (x : Missing) :=
 if ((x.armedForcesAnd551Missing && !x.officialUnauthorizedAbsence552c) || x.civilEmployeeActiveAndMissing5561) &&
    x.serviceJustBeforeInVietnamOrDirectSupportInSoutheastAsia &&
    19610228≤x.missingDayInPayMonth && x.missingDayInPayMonth≤x.vietnamExecutiveOrderLastDay
 then some x.activeServicePayForMonthExPension else none
theorem service_immediately_before (x : Missing) (v : Nat) :
 absentPay x=some v ↔ 19610228≤x.missingDayInPayMonth ∧ x.missingDayInPayMonth≤x.vietnamExecutiveOrderLastDay ∧
   (x.civilEmployeeActiveAndMissing5561 ∨ (x.armedForcesAnd551Missing ∧ ¬x.officialUnauthorizedAbsence552c)) ∧
    x.serviceJustBeforeInVietnamOrDirectSupportInSoutheastAsia ∧ v=x.activeServicePayForMonthExPension := by
 simp [absentPay];grind
def soldier (r : Rank) : Uniform.Combat :=
 ⟨12000,⟨2025,9,1⟩,true,false,none,false,false,r,10758,225⟩
end TaxLaw.ProtectedLaw
