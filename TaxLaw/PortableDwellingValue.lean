import TaxLaw.FamilyTransferOnLaterLiens

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California
deriving instance Repr, FromJson, ToJson for Replacement.Added

structure HomeRelocation where
  original : Replacement.Dwelling
  /-- If present, this is later construction after a granted claim,
      not construction counted towards the acquisition valuation. -/
  additional : Option Replacement.Added := none
  lateYear : Option FamilyLienAdjustments := none
  deriving Repr, ToJson, FromJson

def portableValue (x : HomeRelocation) : Option Realty.Replacement := do
  let s := x.original
  guard (s.individualAndDocumentedUnit && s.mixedPurchaseAndConstructionDatesAllQualify)
  (Realty.replace s.move).toOption

def delayedMoveValue (x : HomeRelocation) : Option Nat := do
  let original ← portableValue x
  let amt ← original.prospectiveUnfactored
  let changes ← x.lateYear
  guard (original.award == .prospective changes.year)
  let adjusted ← BaseYear.compound (100*amt) changes.applicableYears
  return adjusted+changes.factoredAddedCents

def transferBands (m : Realty.Move) : List Finding :=
  let pct := Replacement.percent m
  let ok := m.sold.valid && m.acquired.valid && Realty.inWindow m.sold m.acquired
  let limit := pct*m.originalAdjustedFullCash
  [centsIf ok limit ++ instructionIf (ok && 100*m.replacementFullCash <= limit) "Within equal-or-lesser ceiling.",
   ratioIf (ok && pct == 100) 100 100,
   ratioIf (ok && pct == 105) 105 100,
   ratioIf (ok && pct == 110) 110 100]

def protectLaterBuilding (m : Realty.Move) (a : Replacement.Added) :=
  a.completed.valid && a.notifiedInWriting.valid && a.completed.stamp >= m.filed.stamp &&
    Replacement.protectAddition m a

def laterBuildingTreatment (timely : Bool) (m : Realty.Move) (building : Option Replacement.Added) : List Finding :=
  let ok := timely && building.any (protectLaterBuilding m)
  [instructionIf ok "Preserve relief through this work. No new assessment on completion." ++
    instructionIf (building.isSome && !ok) "Work outside later-construction relief.",
   optionalDate (building.map (fun a => ISO.afterMonths a.completed 6)) ++
    instructionIf building.isSome "Complete within two years of sale and notify in writing within six months after completion.",
   optionalAmount (building.map (fun a => m.replacementFullCash + a.marketIncrement)) ++
    instructionIf building.isSome "Compare combined value with original full cash value under the specified definition."]

def residencePortability (x : HomeRelocation) : List Finding :=
  let s := x.original
  let m := s.move
  let r := portableValue x
  let award := (r.map (·.award)).getD .unavailable
  let ok := award != .unavailable
  let immediate := award == .retroactive
  let late := lateTransferYear award
  let value := (r.map (·.onEvent)).getD 0
  let adjusted := delayedMoveValue x
  let damage := m.disaster.any Realty.victim
  let original := m.originalOwnedOccupiedExemptOn == m.sold || Realty.inWindow m.originalOwnedOccupiedExemptOn m.acquired
  let extra := 100*m.replacementFullCash - Replacement.percent m*m.originalAdjustedFullCash
  let rule := instructionIf true
  [instructionIf (Replacement.prop19Move m) "Governing regime from April 1, 2021.",
   amountIf r.isSome value ++ instructionIf (!ok && r.isSome) "No relocation relief for this claimant." ++ reviewIf r.isNone "Verify event in 2025, dates, eligible title, damage, appraisal and mixed construction.",
   rule "Require all eligibility conditions.",
   dateIf original m.originalOwnedOccupiedExemptOn,
   instructionIf original "Qualifying exemption on sale or within two years of replacement.",
   instructionIf (m.ageAtSale >= 55 || m.severelyPermanentlyDisabled || damage) "Qualifying age, disability or disaster at sale.",
   instructionIf m.occupiesEligibleReplacementAtFiling "Own and occupy replacement as exempt-eligible home at claim.",
   instructionIf (m.bothInCalifornia && Realty.inWindow m.sold m.acquired) "Statewide sale and replacement within two years.",
   instructionIf (Replacement.prop19Move m) "At most one event before April 1, 2021.",
   rule "Include acquired homesite land.",
   countIf (!damage) m.priorAgeOrDisabilityTransfers ++ instructionIf damage "Fire and disaster claims bypass three-use cap." ++ rule "Assessor reports allowed claims and claimant information quarterly to BOE.",
   dateIf r.isSome (ISO.afterMonths m.acquired 36),
   instructionIf late.isSome "Accept late claim prospectively.",
   countIf late.isSome (late.getD 0),
   optionalAmount (r.bind (·.prospectiveUnfactored)) ++ centsIf adjusted.isSome (adjusted.getD 0),
   instructionIf late.isSome "Apply annual §51 inflation.",
   instructionIf late.isSome "Include later new construction.",
   rule "Apply section definitions.",
   countIf (m.ageAtSale >= 55) m.ageAtSale,
   amountIf ok m.originalAdjustedBase,
   rule "Replacement dwelling includes reasonable homesite with specified lease, land contract or mobilehome share. Separate each unit unless qualifying ADUs.",
   rule "Use corresponding original-home rules and incidental ancillary uses.",
   instructionIf (Replacement.combineADUs s) "Count nonseparable ADU or junior ADU complex occupied in one unit as one home.",
   dateIf s.mixedPurchaseAndConstructionDatesAllQualify m.acquired ++ rule "Use later purchase or completion subject to separate later work.",
   amountIf true m.replacementFullCash,
   amountIf true m.originalAdjustedFullCash,
   rule "§75.8 new base ignoring intergenerational exclusion. Adjust annually through replacement.",
   instructionIf damage "If unreconstructed use immediate pre-loss full cash value with required adjustments.",
   instructionIf (m.saleForConsideration && m.saleReassessableAtFullCash) "Sale for consideration triggering reassessment.",
   rule "Claimant requests relief.",
   rule "Test actual home-exemption eligibility without requiring prior grant.",
   instructionIf s.individualAndDocumentedUnit "Individual including trust present beneficiary."] ++
    transferBands m ++
  [instructionIf damage "Damage over half of either land or improvements including restricted access.",
   optionalDate (if immediate then r.map (·.effectiveEvent) else none) ++ rule "Adjust at latest applicable event.",
   dateIf immediate m.sold,
   dateIf immediate m.acquired,
   rule "Use completed construction date when later.",
   amountIf (ok && extra == 0) m.originalAdjustedBase,
   centsIf (ok && extra > 0) extra ++ instructionIf (ok && extra > 0) "Add excess over timing-adjusted threshold under BOE guidance.",
   instructionIf (ok && m.sold.stamp < m.acquired.stamp) "Carry inflation through replacement. Preserve underlying base years.",
   instructionIf immediate "Cancel or refund excess levy.",
   rule "Chapter 3.5 adjustment applies even when purchase preceded sale."] ++
    laterBuildingTreatment immediate m x.additional ++
    [claimPrivacy s.inspection,rule "BOE may prescribe forms and regulations after consultation.",
     rule "Apply emergency Administrative Procedure Act authority."]

def repeatSeniorMove (count : Nat) (fire : Bool) : HomeRelocation :=
  let d := if fire then some (Realty.Damage.mk true 0 100000 150001 300000) else none
  let m := { Cases.boeMove with priorAgeOrDisabilityTransfers := count, disaster := d }
  { original := ⟨m,true,true,false,false,true,.party⟩ }

def movedThenAdded (value : Nat) : HomeRelocation :=
  let s := (repeatSeniorMove 2 false).original
  { original := {s with move := {s.move with replacementFullCash := 390000}},
    additional := some ⟨true,⟨2026,1,7⟩,⟨2026,7,7⟩,value⟩ }

def additionRelief (x : HomeRelocation) :=
  (portableValue x).any (fun r => r.award == .retroactive) &&
    x.additional.any (protectLaterBuilding x.original.move)

theorem fourth_disaster_move_permitted_after_three_age_claims :
    (portableValue (repeatSeniorMove 3 false)).map (·.award) = some .unavailable ∧
    (portableValue (repeatSeniorMove 3 true)).map (·.onEvent) = some 280000 := by decide +kernel

theorem post_move_work_ceiling_is_unenhanced_original_value :
    additionRelief (movedThenAdded 10000) = true ∧
    additionRelief (movedThenAdded 10001) = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
