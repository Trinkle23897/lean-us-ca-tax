import TaxLaw.CaliforniaCorporateRecipients

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Charity

/-- For California the governmentOrPublicVI tag denotes §24359(a)
    or (b). The two supporting charity tags include §23701d status. -/
structure StateEasement where
  land : Land
  contributionYear : Nat := 2025
  returnYearBegan : Nat := 2025
  nationalRegister : Bool := false
  districtAndInteriorCertification : Bool := false
  districtQualifiedAtTransferOrExtendedReturnDate : Bool := false
  appraisal : Bool := false
  photos : Bool := false
  developmentRestrictions : Bool := false
  subsurface : Bool := false
  mineralAccess : Bool := false
  deriving Repr, FromJson, ToJson

def protectedLandCA (x : StateEasement) : Land :=
  let district := x.districtAndInteriorCertification && x.districtQualifiedAtTransferOrExtendedReturnDate
  let aim := match x.land.purpose with
    | .historicBuilding _ => .historicBuilding (x.nationalRegister || district)
    | p => p
  { x.land with purpose := aim
                appraisalPhotosRestrictionsFiled :=
                  x.returnYearBegan<2010 || (x.appraisal && x.photos && x.developmentRestrictions) }

def landPurposeRows (x : StateEasement) : List Finding :=
  let a := protectedLandCA x
  let ins := instructionIf
  let exterior := a.districtExteriorRestriction
  let exteriorOK := a.entireExteriorAndNoInconsistentChange &&
    a.perjuryAgreementDoneePurposeCapacityCommitment && a.appraisalPhotosRestrictionsFiled
  let filing := exterior && x.returnYearBegan≥2010
  let purpose := conservationPurpose a.purpose && a.protectedForeverExclusively &&
    (!exterior || exteriorOK) && (!a.retainedMineralAndSurfaceMiningPossible || a.separatedEstatesMiningNegligible)
  let scenic := match a.purpose with | .openSpace s _ b => s && b | _ => false
  let policy := match a.purpose with | .openSpace _ p b => p && b | _ => false
  let openArea := scenic || policy
  [ins (qualifies a) "§24357.2 partial-interest exception." ++ amountIf (!qualifies a) 0,
   ins (a.interest != .other) "Eligible real property interest.",
   ins (a.organization != .other) "Eligible donee.",
   ins purpose "Conservation purpose exclusively protected.",
   ins (a.interest != .other) "Interest is on the statutory list.",
   ins (a.interest == .wholeExceptQualifiedMineral) "Entire interest except any qualified mineral interest.",
   ins (a.interest == .remainder) "Remainder.",
   ins (a.interest == .perpetualUseRestriction) "Perpetual use restriction.",
   ins (a.organization != .other) "Qualifying organization.",
   ins (a.organization == .governmentOrPublicVI) "§24359(a) or (b) donee.",
   ins (a.organization == .charity509a2 || a.organization == .charity509a3ControlledByEither) "§23701d organization meeting the extra test.",
   ins (a.organization == .charity509a2) "Meets §509(a)(2).",
   ins (a.organization == .charity509a3ControlledByEither) "Controlled §509(a)(3) organization.",
   ins (conservationPurpose a.purpose) "Eligible conservation purpose.",
   ins (a.purpose matches .recreationOrEducationOfGeneralPublic) "Outdoor recreation or education.",
   ins (a.purpose matches .relativelyNaturalHabitat) "Relatively natural habitat or similar ecosystem.",
   ins openArea "Protected open space, including farmland and forest.",
   ins scenic "Public scenic enjoyment.",
   ins policy "Delineated government conservation policy and significant public benefit.",
   ins ((a.purpose matches .historicLand) || historic a) "Historic land area or certified structure.",
   ins (exterior && !exteriorOK) "Exterior restriction fails exclusive-purpose requirements.",
   ins (exterior && a.entireExteriorAndNoInconsistentChange) "Entire exterior, height and historical character preserved.",
   ins (exterior && a.perjuryAgreementDoneePurposeCapacityCommitment) "Bilateral written certification of purpose, qualification, resources and enforcement commitment.",
   ins filing "Return must contain all three items.",
   ins (filing && x.appraisal) "Qualified appraisal.",
   ins (filing && x.photos) "Entire exterior photographs.",
   ins (filing && x.developmentRestrictions) "All restrictions on development.",
   ins (historic a) "Certified historic structure.",
   ins x.nationalRegister "National Register.",
   ins x.districtAndInteriorCertification "Registered historic district and Interior certification.",
   ins x.districtQualifiedAtTransferOrExtendedReturnDate "Qualified at transfer or extended return due date.",
   ins purpose "Permanence and mineral tests.",
   ins a.protectedForeverExclusively "Protected in perpetuity.",
   ins (a.retainedMineralAndSurfaceMiningPossible && !a.separatedEstatesMiningNegligible) "Possible surface mining overrides qualification.",
   ins a.separatedEstatesMiningNegligible "Estates remain separated and surface mining possibility negligible.",
   ins (x.subsurface || x.mineralAccess) "Qualified mineral interest.",
   ins x.subsurface "Subsurface oil, gas or other minerals.",
   ins x.mineralAccess "Right of access.",
   ins (x.contributionYear≥2010) "Amendments apply by contribution date."]

def easementPhotos (yes : Bool) : StateEasement :=
  { land := ⟨.perpetualUseRestriction,.governmentOrPublicVI,.historicBuilding true,
              true,false,false,true,true,true,false⟩,
    districtAndInteriorCertification := true, districtQualifiedAtTransferOrExtendedReturnDate := true,
    appraisal := true, photos := yes, developmentRestrictions := true }

theorem historic_return_needs_all_items :
    qualifies (protectedLandCA (easementPhotos true)) = true ∧
    qualifies (protectedLandCA (easementPhotos false)) = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
