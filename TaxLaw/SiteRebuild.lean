import TaxLaw.Reconstruction
import TaxLaw.BaseYear

namespace TaxLaw.Build
open Lean SourceReading California

/-- One separately valued part. Ordinary repair versus substantial
    equivalence, utility and use are assessor determinations. -/
inductive Activity where
  | addition | alteration (majorRehab effectivelyNew convertsUse : Bool)
  | calamity (timely equivalent taken69 : Bool)
  | undergroundTankCompliance
  | structureAfterRequiredTankWork (otherwiseNew timely equivalent : Bool)
  | repair

def newPart : Activity → Bool
  | .addition => true
  | .alteration a b c => a || b || c
  | .calamity time same bar => bar || !(time && same)
  | .structureAfterRequiredTankWork covered time same => covered && !(time && same)
  | _ => false

def construction : Article "CA:70" :=
  ⟨direct (fun x : Bool × Activity × Nat => x.1)
    (fun x => if newPart x.2.1 then some x.2.2 else none)⟩

inductive Incident where
  | camp | woolsey | mountain | franklin | la (fire : Realty.Fire) | other
  deriving Repr, DecidableEq, ToJson, FromJson

def recent : Incident → Bool
  | .mountain | .franklin => true
  | .la fire => fire != .other
  | _ => false

/-- Stats. 2025 ch. 549. Determination year is the fiscal year
    starting July 1. Applicability of this text is a separate gate. -/
def window (year : Nat) (fire : Incident) (d : Date) :=
  if (year ≥ 2018 && (fire == .camp || fire == .woolsey) &&
        20181101 ≤ d.stamp && d.stamp ≤ 20181130) ||
      (year ≥ 2025 && recent fire && 20241101 ≤ d.stamp && d.stamp < 20250201) then 8 else 5

structure Site where
  disaster : Date
  completion : Date
  fiscalStart : Nat
  event : Incident
  harm : Realty.Damage
  originalOwnersAndSite : Bool
  received69 : Bool
  adjustedBase : Nat
  sameUseAndGovernmentRestrictions : Nat
  dissimilar : Nat
  deriving Repr, ToJson, FromJson

def withinYears (x : Site) := window x.fiscalStart x.event x.disaster
def threshold (x : Site) := 120*(x.harm.previousLand+x.harm.previousBuilding)
def covered (x : Site) :=
  x.disaster.stamp ≥ 20170101 && x.originalOwnersAndSite && !x.received69 &&
    x.harm.eligibleEmergency && 2*x.harm.buildingLoss > x.harm.previousBuilding &&
    ISO.within x.disaster (12*withinYears x) x.completion &&
    x.sameUseAndGovernmentRestrictions > 0

structure Finding where
  years : Nat
  ceilingCents : Nat
  newConstructionCents : Option Nat
  baseCents : Option Nat
  bars69 : Bool
  deriving Repr, ToJson, DecidableEq

/-- None means reconsider §70(c), §170 or another basis, including
    exclusion of the equivalent portion even without §70.5. -/
def finding (s : Site) : Finding :=
  if !covered s then ⟨withinYears s,threshold s,none,none,false⟩ else
    let extra := 100*s.dissimilar + (100*s.sameUseAndGovernmentRestrictions-threshold s)
    let base := Replacement.localBase s.adjustedBase (s.harm.previousBuilding+s.harm.previousLand)
                   s.sameUseAndGovernmentRestrictions s.dissimilar
    ⟨withinYears s,threshold s,some extra,some base,true⟩

def rebuildSite (s : Site) : Except String Finding := do
  if !s.disaster.valid || !s.completion.valid2025 || s.disaster.stamp ≥ s.completion.stamp ||
      s.fiscalStart != 2025 || !(ISO.afterMonths s.disaster (12*withinYears s)).valid || s.harm.buildingLoss > s.harm.previousBuilding ||
      s.harm.landLoss > s.harm.previousLand then throw "Review dates and appraisal for fiscal year 2025–26"
  return finding s

def reconstruction : Article "CA:70.5" :=
  ⟨direct (fun x => (rebuildSite x).toOption.isSome) finding⟩

def camp (loss comparable : Nat) : Site :=
  ⟨⟨2018,11,8⟩,⟨2025,11,15⟩,2025,.camp,⟨true,100000,100000,loss,500000⟩,
    true,false,310000,comparable,25000⟩

theorem buildings_only (x : Site) (minor : 2*x.harm.buildingLoss ≤ x.harm.previousBuilding) :
    (finding x).baseCents = none := by simp [finding,covered,Nat.not_lt.mpr minor]

theorem limit_and_excess :
    (finding (camp 250000 800000)).baseCents = none ∧
    (finding (camp 250001 720000)).baseCents = some 33500000 ∧
    (finding (camp 250001 800000)).baseCents = some 41500000 ∧
    (finding (camp 250001 270000)).baseCents = some 29500000 := by decide +kernel

theorem la_window :
    window 2025 (.la .eaton) ⟨2025,1,8⟩ = 8 ∧ window 2024 (.la .eaton) ⟨2025,1,8⟩ = 5 ∧
    window 2025 .other ⟨2025,1,8⟩ = 5 ∧ window 2025 (.la .eaton) ⟨2025,2,1⟩ = 5 := by decide +kernel

inductive Filing where
  | permit
  | occupancyOrCompletion
  | tentativeMap (ordinance : Bool)
  | plans (multipleIdentical allIdentify changedArea : Bool)

def transmission : Filing → String
  | .permit => "Issuer to assessor as soon as possible"
  | .occupancyOrCompletion => "Issuer to assessor within 30 days"
  | .tentativeMap required => if required then "Submit map and conditions promptly" else "No mandate under (d)"
  | .plans many link changed => if many && link && !changed then "May submit one scale copy"
    else "Submit scale plans identifying any alteration, transmit promptly on final approval"

def copies : Article "CA:72" := ⟨direct (fun _ => true) transmission⟩
end TaxLaw.Build
