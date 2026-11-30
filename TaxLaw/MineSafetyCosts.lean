import TaxLaw.RefinerElections

namespace TaxLaw.IncomeDeductionsLaw
open Lean
open California (Date)

inductive SafetyItem where
  | constantCommunicationOutside | continuousOutsideTracking
  | selfRescuer (oxygenMinutes : Nat)
  | positionedSupply (survivalHoursEveryMinerWithRescuer : Nat)
  | mineWideMonitoring (carbonMonoxide methane oxygen smoke : Bool)
  | other
  deriving Repr, DecidableEq, ToJson, FromJson

def safetyClass : SafetyItem → Nat
  | .constantCommunicationOutside => 1
  | .continuousOutsideTracking => 2
  | .selfRescuer minutes => if minutes ≥ 90 then 3 else 0
  | .positionedSupply hours => if hours ≥ 48 then 4 else 0
  | .mineWideMonitoring co methane oxygen smoke => if co && methane && oxygen && smoke then 5 else 0
  | .other => 0

structure SafetyExpense where
  item : SafetyItem
  undergroundUS : Bool
  originalUse : Bool
  costIncurred : Date
  placed : Date
  returnsElectionIdentifiesProperty : Bool
  revokedByConsent : Bool
  reportFiled : Bool
  cost : Nat
  specifiedIn179 : Nat
  deriving Repr, ToJson, FromJson

def safetyInstalled (x : SafetyExpense) :=
  x.placed.valid && x.placed.stamp > 20061220 && x.placed.stamp ≤ 20171231
def safetyQualifies (x : SafetyExpense) :=
  x.undergroundUS && x.originalUse && safetyInstalled x && safetyClass x.item > 0
def safetyAllowed (x : SafetyExpense) :=
  safetyQualifies x && x.returnsElectionIdentifiesProperty && !x.revokedByConsent && x.reportFiled &&
  x.costIncurred.valid && x.costIncurred.stamp > 20061220 && x.specifiedIn179 ≤ x.cost

theorem new_safety_equipment_cutoff (x : SafetyExpense) (late : 20171231 < x.placed.stamp) :
    safetyAllowed x = false := by
  have out : ¬ (x.placed.stamp ≤ 20171231) := Nat.not_le.mpr late
  simp [safetyAllowed,safetyQualifies,safetyInstalled,out]

def safetyRows (x : SafetyExpense) : List EstimateLine :=
  let group := safetyClass x.item
  [shareLine (safetyAllowed x) (x.cost-x.specifiedIn179) 2 ++
     taxLine (safetyAllowed x) "Expense in the service year.",
   taxLine x.returnsElectionIdentifiesProperty "Property-specific election on the return.",
   taxUnless x.returnsElectionIdentifiesProperty x.revokedByConsent "Consent required for revocation.",
   taxLine (safetyQualifies x) "Advanced equipment for a U.S. underground mine.",
   taxLine x.originalUse "Original use by the taxpayer.",
   quarterDate (safetyInstalled x) x.placed,
   numbers (group > 0) group,
   taxLine (group == 1) "Emergency connection outside mine.",
   taxLine (group == 2) "Continuous electronic tracking from outside.",
   taxLine (group == 3) "Self-rescuer with at least 90 minutes of oxygen.",
   taxLine (group == 4) "At least 48 hours of combined supplies for every miner.",
   taxLine (group == 5) "Complete mine-wide monitoring and smoke detection.",
   baseLine (x.specifiedIn179 > 0) x.specifiedIn179 ++
     taxLine (x.specifiedIn179 > 0) "Exclude the cost specified in the §179 election.",
   taxLine (!x.reportFiled) "Required mine report missing. Deny deduction.",
   taxLine (x.placed.stamp > 20171231) "Property is beyond the sunset."]

def safetySample : SafetyExpense :=
  ⟨.selfRescuer 90,true,true,⟨2017,3,1⟩,⟨2017,12,31⟩,true,false,true,19000,1000⟩

end TaxLaw.IncomeDeductionsLaw
