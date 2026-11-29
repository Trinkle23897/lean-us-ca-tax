import TaxLaw.DisabilityComparisons
import TaxLaw.VeteranClaim
import TaxLaw.PropertyIncome
import TaxLaw.AnnualHomeTax
namespace TaxLaw.Subclauses
open Lean
-- Only authorized ratings and separately established loss-of-use
-- findings. Discharge character, campaign and VA determinations
-- are external medical and service-record facts.
inductive Force where
  | army | navy | airForce | marines | spaceForce | coastGuard | other
  deriving DecidableEq,Repr,ToJson,FromJson
inductive Period where
  | war | peaceMedalIssuedByCongress | peaceReleasedForServiceDisability | other
  deriving DecidableEq,Repr,ToJson,FromJson
structure Service where
  arm : Force
  servingOrOtherThanDishonorable : Bool
  period : Period
  vaMedicalEligibility : Bool
  deriving Repr,ToJson,FromJson
inductive LimbUse where
  | amputated | lostByAnkylosis | lostByProgressiveMuscularDystrophy | lostByParalysis
  | other | intact
  deriving DecidableEq,Repr,ToJson,FromJson
def limb (l : LimbUse) := l != .intact && l != .other
structure Eye where
  acuityNumerator : Nat
  acuityDenominator : Nat
  concentricFieldMilliDegrees : Nat
  deriving Repr,ToJson,FromJson
def Eye.covered (e : Eye) :=
  0 < e.acuityDenominator && (e.acuityNumerator*200 ≤ 5*e.acuityDenominator ||
    e.concentricFieldMilliDegrees ≤ 5000)
structure Injury where
  left : Eye
  right : Eye
  armL : LimbUse
  armR : LimbUse
  legL : LimbUse
  legR : LimbUse
  serviceConnected : Bool
  ratingByVAOrDischargingForce : Bool
  percent : Nat
  compensationAt100ForInabilityToSecureOrFollowSubstantiallyGainfulOccupation : Bool
  deriving Repr,ToJson,FromJson
def injuryRating (z : Injury) : Relief.Disabled :=
  ⟨z.left.covered && z.right.covered,
   ([z.armL,z.armR,z.legL,z.legR].filter limb).length,z.percent,
   z.compensationAt100ForInabilityToSecureOrFollowSubstantiallyGainfulOccupation,
   z.serviceConnected && z.ratingByVAOrDischargingForce⟩
def armedClaim (s : Service) (z : Injury) :=
  Relief.Claimant.veteran (s.arm != .other && s.servingOrOtherThanDishonorable)
     (s.period != .other) s.vaMedicalEligibility (injuryRating z)
theorem service_cases (s : Service) (z : Injury) :
    Relief.meets (armedClaim s z) = some true ↔
    z.percent ≤ 100 ∧ s.arm ≠ .other ∧ s.servingOrOtherThanDishonorable ∧ s.period ≠ .other ∧
    s.vaMedicalEligibility ∧
    ((z.left.covered ∧ z.right.covered) ∨
      ([z.armL,z.armR,z.legL,z.legR].filter limb).length ≥ 2 ∨
      ((z.percent = 100 ∨ z.compensationAt100ForInabilityToSecureOrFollowSubstantiallyGainfulOccupation) ∧
        z.serviceConnected ∧ z.ratingByVAOrDischargingForce)) := by
  by_cases a : z.percent > 100 <;> simp [Relief.meets,armedClaim,injuryRating,Relief.disabled,a,and_assoc,or_assoc] <;> omega
theorem acuity_edge :
    Eye.covered ⟨5,200,90000⟩ ∧ ¬Eye.covered ⟨6,200,5001⟩ ∧ Eye.covered ⟨6,200,5000⟩ :=
  by decide +kernel
theorem limb_causes (l : LimbUse) :
    limb l ↔ l = .amputated ∨ l = .lostByAnkylosis ∨ l = .lostByProgressiveMuscularDystrophy ∨
       l = .lostByParalysis := by cases l <;> decide +kernel
end TaxLaw.Subclauses
