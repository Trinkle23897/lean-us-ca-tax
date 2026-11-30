import TaxLaw.IntergenerationalAwardDates

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California Realty
deriving instance Repr, FromJson, ToJson for Replacement.Home19

/-- Identifies the target lien. Index list is the applicable §51
    history, omitting any years without adjustment under §75.18.
    Added construction is already separately valued at that lien. -/
structure FamilyLienAdjustments where
  year : Nat
  applicableYears : List BaseYear.Annual
  factoredAddedCents : Nat
  deriving Repr, ToJson, FromJson

structure NewFamilyParcel where
  claim : Replacement.Home19
  asset : IntergenerationalAsset := .realty
  laterLien : Option FamilyLienAdjustments := none
  deriving Repr, ToJson, FromJson

def awardForParcel (p : NewFamilyParcel) : Option RealLaw.AtEvent := do
  let s := p.claim
  guard (s.assessorAcceptsProof && eligibleDwellingAsset p.asset)
  guard (s.lastOccupantLostQualification.all (fun d => d.valid && d.stamp >= s.unit.date.stamp))
  RealLaw.familyEvent s.unit

def rollAtNextFamilyLien (p : NewFamilyParcel) : Option Nat := do
  let answer ← awardForParcel p
  let changes ← p.laterLien
  guard (changes.year >= p.claim.unit.date.year)
  let home := p.claim.unit.claim.any (fun c => match c.premises with | .home .. => true | _ => false)
  let reverted := home && (Replacement.endEnrollment p.claim).any (fun (_,y,_) => y == changes.year)
  let base ← if reverted then answer.revertBeforeFactoring
    else if lateTransferYear answer.relief == some changes.year then answer.laterUnfactored else none
  let value ← BaseYear.compound (100*base) changes.applicableYears
  return value+changes.factoredAddedCents

def applyEarlierClaimClock (x : NewFamilyParcel) : NewFamilyParcel :=
  { x with claim := { x.claim with unit := RealLaw.noExtraWindow x.claim.unit } }

def propertyClaimRules (sb293 : Bool) (facts : NewFamilyParcel) : List Finding :=
  let x := if sb293 then facts else applyEarlierClaimClock facts
  let rule := instructionIf true
  let p := x.claim
  let t := p.unit
  let d := t.date
  let result := awardForParcel x
  let awarded := (result.map (·.relief)).getD .unavailable
  let eligible := awarded != .unavailable
  let present := t.claim.isSome
  let c := t.claim.getD ⟨false,.unrelated,.familyFarm false,d,none,none,none⟩
  let home := match c.premises with | .home .. => true | _ => false
  let farm := present && !home
  let farmRule := instructionIf farm
  let stopped := if eligible && home then Replacement.endEnrollment p else none
  let adjusted := rollAtNextFamilyLien x
  let increased := t.fullCash >= t.oldFactored + Realty.familyLimit d
  let onStop := stopped.any (fun (_,y,_) => x.laterLien.any fun l => l.year == y)
  let extended := match c.premises with
    | .home _ _ filing => result.isSome && extension d c 12 filing
    | _ => false
  [amountIf result.isSome ((result.map (·.assessedAtChange)).getD 0) ++ instructionIf (awarded == .retroactive) "Exclusion effective at transfer." ++ instructionIf (!eligible && result.isSome) "No intergenerational relief. Check other title exclusions." ++ reviewIf (result.isNone && eligibleDwellingAsset x.asset) "Verify 2025 valuation date, certified claim and supporting events.",
   instructionIf (home && family c.parties) "Parent–child or grandparent–grandchild home. Nonstep linking parents deceased on grandparent transfer.",
   instructionIf (home && used d c.premises) "Eligible original home. Principal residence within one year.",
   instructionIf (home && timelyResidence d c) "Timely homeowners’ or disabled veterans’ filing." ++ optionalDate (stopped.map Prod.fst),
   amountIf stopped.isSome t.fullCash ++ centsIf (adjusted.isSome && onStop) (adjusted.getD 0) ++ instructionIf stopped.isSome "At next lien enroll transfer-date value with annual adjustments after loss of last qualifying occupant.",
   instructionIf (farm && family c.parties && used d c.premises) "Qualifying family farm use. Apply same linking-parent test.",
   farmRule "Apply limit separately to each legal farm parcel.",
   farmRule "Exclude any home parcel from farm designation.",
   farmRule "Home parcel may independently qualify as family residence.",
   instructionIf present "File required county exclusion claim." ++ instructionIf (!present) "Claim required for relief.",
   claimPrivacy p.requesting,
   amountIf eligible (RealLaw.amount19 t) ++ centsIf (adjusted.isSome && !onStop) (adjusted.getD 0),
   amountIf eligible t.oldFactored,
   amountIf d.valid2025 (Realty.familyLimit d) ++ rule "Constitutionally indexed allowance for one parcel.",
   amountIf (eligible && !increased) 0,
   amountIf (eligible && increased) (t.fullCash - (t.oldFactored+Realty.familyLimit d)),
   rule "Use section-specific definitions."] ++
    childDefinitions c.parties ++
  [rule "Transferee parent, child, grandparent or grandchild.",
   rule "Transferor grandparent, parent, grandchild or child.",
   farmRule "Cultivation, pasture, grazing or production under Government Code §51201 as of January 2020.",
   instructionIf home "Exempt-eligible owned and occupied residence plus reasonably sized homesite.",
   amountIf present t.oldFactored ++ rule "Apply adjusted §110.1 full cash value before transfer.",
   rule "Grandchild through eligible child."] ++
    propertyCategories x.asset ++
  [rule "BOE prescribes claim on assessor consultation.",
   dateIf (present && result.isSome) (ISO.afterMonths d 36) ++ optionalDate c.endOfOccupancyOrThirdPartyTransfer ++ rule "File before earlier disposition or occupancy loss if applicable.",
   optionalDate (c.mailedSupplementalOrEscape.map (fun n => ISO.afterMonths n 6)) ++ rule "Independent notice-based supplemental or escape filing window."] ++
    (if sb293 then
      fireClaimDetails d c (present && result.isSome) ++
        [optionalDate (if extended then c.mailedSupplementalOrEscape.map (fun n => ISO.afterMonths n 12) else none) ++
          instructionIf extended "Residential exemption filing within one year after notice. Original move-in deadline still applies.",
         instructionIf c.wildfire.isSome "Special claims must precede January 1, 2031."]
     else []) ++
    delayedTransferRows awarded ++ lateClaimNotices {p.notices with eligible := eligible} ++
    [rule "BOE may issue regulations after assessor consultation and prescribe forms.",
     rule "Deemed emergency under Government Code §11340 et seq."]

def parentHouseAdvance (day : Nat) : NewFamilyParcel :=
  let gift := {Cases.gift with date := ⟨2025,2,day⟩}
  { claim := ⟨gift,true,false,false,none,⟨some 52,some 61,true,200,true⟩,.party⟩ }

def reassessedAfterFire (lateMove : Bool) : NewFamilyParcel :=
  let x := parentHouseAdvance 16
  { x with claim := {x.claim with unit := RealLaw.outOfTime lateMove} }

def lastEligibleOwner : NewFamilyParcel :=
  let x := parentHouseAdvance 16
  { x with
    claim := {x.claim with lastOccupantLostQualification := some ⟨2025,12,1⟩},
    laterLien := some ⟨2026,[⟨20260101,.october,100,103⟩],0⟩ }

theorem consecutive_days_change_inherited_base :
    (awardForParcel (parentHouseAdvance 15)).map (·.baseAtChange) = some 377400 ∧
    (awardForParcel (parentHouseAdvance 16)).map (·.baseAtChange) = some 355414 := by decide +kernel

theorem loss_of_use_reinstates_indexed_date_of_transfer_market :
    rollAtNextFamilyLien lastEligibleOwner = some 142800000 := by decide +kernel

theorem fire_filing_extension_changes_notice_but_preserves_residency_test :
    (awardForParcel (applyEarlierClaimClock (reassessedAfterFire false))).map (·.relief) = some (.prospective 2026) ∧
    (awardForParcel (reassessedAfterFire false)).map (·.relief) = some .retroactive ∧
    (awardForParcel (reassessedAfterFire true)).map (·.relief) = some .unavailable := by decide +kernel

def yearEndFireNotice (reviewed : Date) : Realty.FireRelief :=
  ⟨.eaton,true,⟨2025,1,7⟩,true,⟨2025,12,12⟩,reviewed⟩

theorem extended_notice_law_begins_on_new_year :
    Realty.fireConditions ⟨2025,2,16⟩ (yearEndFireNotice ⟨2025,12,31⟩) = false ∧
    Realty.fireConditions ⟨2025,2,16⟩ (yearEndFireNotice ⟨2026,1,1⟩) = true := by decide +kernel
end TaxLaw.CorporateEarningsLaw
