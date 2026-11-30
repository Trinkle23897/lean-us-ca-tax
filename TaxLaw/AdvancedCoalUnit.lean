import TaxLaw.IndustrialCertificates

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

inductive CoalInput where
  | anthracite | bituminous | subbituminous | lignite | peat | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure ElectricUnit where
  electricalShareBps : Nat
  integratedGasificationDualCycle : Bool
  coal : CoalInput
  heatBtuPerPound : Nat
  designNetBtuPerKwh : Nat
  higherHeatingValueAndReferenceConditions : Bool
  existedOn20050808 : Bool
  currentEfficiencyBps : Nat
  earlierEfficiencyBps : Nat
  so2RemovalBps : Nat
  substantiallyAllSubbituminous : Bool
  so2ThirtyDayMillipoundsPerMmBtu : Nat
  noxMillipoundsPerMmBtu : Nat
  pmMillipoundsPerMmBtu : Nat
  mercuryRemovalBps : Nat
  deriving Repr, ToJson, FromJson

def efficiencyGain (u : ElectricUnit) :=
  if u.heatBtuPerPound > 9000 then 700 else if u.heatBtuPerPound ≥ 7000 then 600 else 400
def refitPass (u : ElectricUnit) :=
  u.existedOn20050808 && u.currentEfficiencyBps ≥ 3500 &&
    u.currentEfficiencyBps ≥ u.earlierEfficiencyBps+efficiencyGain u
def heatRateMillionths (u : ElectricUnit) :=
  let decrement := (13500-u.heatBtuPerPound) * (if u.heatBtuPerPound ≤ 7000 then 18 else 13)
  u.designNetBtuPerKwh * (1000000-decrement)
def heatPass (u : ElectricUnit) :=
  u.higherHeatingValueAndReferenceConditions && u.designNetBtuPerKwh > 0 &&
    heatRateMillionths u ≤ 8530*1000000
def sulfurPass (u : ElectricUnit) :=
  u.so2RemovalBps ≥ 9900 || (u.substantiallyAllSubbituminous && u.so2ThirtyDayMillipoundsPerMmBtu ≤ 40)
def emissionsPass (u : ElectricUnit) :=
  sulfurPass u && u.noxMillipoundsPerMmBtu ≤ 70 && u.pmMillipoundsPerMmBtu ≤ 15 &&
    u.mercuryRemovalBps ≥ 9000
def unitAdvanced (u : ElectricUnit) :=
  u.coal != .other && u.electricalShareBps ≥ 5000 && emissionsPass u &&
    (u.integratedGasificationDualCycle || heatPass u || refitPass u)

structure CoalProject where
  award : ProjectAward
  unit : ElectricUnit
  additionalProgram : Bool
  reallocated : Bool
  originalIGCCAllocation : Bool
  domestic : Bool
  coalShareBps : Nat
  capacityAtSiteMW : Nat
  expectedUseBps : Nat
  siteControl : Bool
  authorizations : Bool
  retrofitOrRepower : Bool
  turbinePurchasedOrUnderContract : Bool
  integratedCaptureReady : Bool
  byproductUtilization : Bool
  qualifiedResearchPartner : Bool
  otherBenefits : Bool
  approvedCaptureBps : Nat
  attainedAndMaintained : Bool
  partOfProject : Bool
  necessaryForGasification : Bool
  siteMove : Option Relocation
  deriving Repr, ToJson, FromJson

def coalCaptureThreshold (p : CoalProject) := if !p.additionalProgram then 0 else if p.reallocated then 7000 else 6500
def coalAward (p : CoalProject) : Production.CoalAward :=
  if p.additionalProgram then .additional else if p.originalIGCCAllocation then .integrated else .other
def coalDesign (p : CoalProject) :=
  unitAdvanced p.unit && p.domestic && p.coalShareBps ≥ 7500 && p.capacityAtSiteMW ≥ 400 &&
    p.expectedUseBps > 5000 && p.siteControl && p.authorizations &&
    (p.retrofitOrRepower || p.turbinePurchasedOrUnderContract) &&
    p.approvedCaptureBps ≥ coalCaptureThreshold p &&
    (p.additionalProgram || p.originalIGCCAllocation == p.unit.integratedGasificationDualCycle)
def coalKnown (p : CoalProject) :=
  awardKnown p.award && p.unit.heatBtuPerPound > 0 &&
    [p.unit.electricalShareBps,p.unit.currentEfficiencyBps,p.unit.earlierEfficiencyBps,
      p.unit.so2RemovalBps,p.unit.mercuryRemovalBps,p.coalShareBps,p.expectedUseBps,p.approvedCaptureBps].all (· ≤ 10000)
def coalEligible (p : CoalProject) :=
  coalKnown p && fossilAsset p.award && limitsMet p.award 2 5 && coalDesign p &&
    p.partOfProject && (!p.unit.integratedGasificationDualCycle || p.necessaryForGasification) &&
    p.siteMove.all authorizeMove
def coalNeedsRecapture (p : CoalProject) :=
  p.award.timelySurvivingAgencyAward && p.additionalProgram && !p.attainedAndMaintained
def coalDetermined (p : CoalProject) :=
  if coalEligible p then certifiedAmount p.award (Production.fossilRate (coalAward p)) else 0

def coalTest (share : Nat) : CoalProject :=
  let unit := ElectricUnit.mk 5000 false .subbituminous 7000 9800 true true 3500 2900
    9500 true 40 70 15 9000
  ⟨testAward,unit,true,true,false,true,7500,400,5001,true,true,true,false,false,
    false,true,false,share,true,true,false,none⟩

theorem coal_reallocation_threshold :
    coalDetermined (coalTest 6999) = 0 ∧ coalDetermined (coalTest 7000) = 54000 ∧
    coalDetermined {(coalTest 7000) with unit := {(coalTest 7000).unit with earlierEfficiencyBps := 2901}} = 0 ∧
    coalDetermined {(coalTest 7000) with unit := {(coalTest 7000).unit with so2ThirtyDayMillipoundsPerMmBtu := 41}} = 0 ∧
    coalNeedsRecapture {(coalTest 7000) with attainedAndMaintained := false} := by decide +kernel

end TaxLaw.BusinessCreditsLaw
