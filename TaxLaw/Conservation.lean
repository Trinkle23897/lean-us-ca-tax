import TaxLaw.Donations

/-! IRC §§170(h), (f)(13),(14),(19). Test EACH pass-through tier.
    Relevant basis already excludes §752 and is allocated to the
    real property per §755 and the applicable regulations. -/
namespace TaxLaw.Charity
open Lean

inductive Interest where
  | wholeExceptQualifiedMineral | remainder | perpetualUseRestriction | other
  deriving DecidableEq, Repr, ToJson, FromJson

inductive LandDonee where
  | governmentOrPublicVI | charity509a2 | charity509a3ControlledByEither | other
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Purpose where
  | recreationOrEducationOfGeneralPublic | relativelyNaturalHabitat
  | openSpace (publicScenic clearGovernmentPolicy significantBenefit : Bool)
  | historicLand | historicBuilding (listedOrDistrictCertifiedAtTransferOrDueDate : Bool)
  | other
  deriving Repr, ToJson, FromJson

def conservationPurpose : Purpose → Bool
  | .openSpace scenic policy substantial => (scenic || policy) && substantial
  | .historicBuilding yes => yes
  | .other => false
  | _ => true

structure Land where
  interest : Interest
  organization : LandDonee
  purpose : Purpose
  protectedForeverExclusively : Bool
  retainedMineralAndSurfaceMiningPossible : Bool
  separatedEstatesMiningNegligible : Bool
  districtExteriorRestriction : Bool
  entireExteriorAndNoInconsistentChange : Bool
  perjuryAgreementDoneePurposeCapacityCommitment : Bool
  appraisalPhotosRestrictionsFiled : Bool
  deriving Repr, ToJson, FromJson

def qualifies (p : Land) :=
  p.interest != .other && p.organization != .other && conservationPurpose p.purpose &&
    p.protectedForeverExclusively &&
    (!p.retainedMineralAndSurfaceMiningPossible || p.separatedEstatesMiningNegligible) &&
    (!p.districtExteriorRestriction || (p.entireExteriorAndNoInconsistentChange &&
      p.perjuryAgreementDoneePurposeCapacityCommitment && p.appraisalPhotosRestrictionsFiled))

def needsFee (ca : Bool) (p : Land) (claim : Nat) :=
  !ca && p.districtExteriorRestriction && claim > 10000

def rehabReduction (fmv previousFiveYears47 buildingFMV : Nat) :=
  (fmv*previousFiveYears47+buildingFMV/2)/buildingFMV

theorem mandatory_perpetuity (p : Land) (s : Bool) (n : Nat) :
    (qualifies p = true → p.protectedForeverExclusively = true) ∧
    (needsFee s p n = true ↔ s = false ∧ p.districtExteriorRestriction = true ∧ n > 10000) := by
  simp [qualifies,needsFee,and_assoc]; grind

def farmer (farmGross totalGross : Nat) := 2*farmGross > totalGross && farmGross ≤ totalGross

def fullLimit (corporate farm landInOrAvailableForProduction keepAvailable stockTradable : Bool) :=
  farm && (if corporate then !stockTradable && landInOrAvailableForProduction && keepAvailable
    else !landInOrAvailableForProduction || keepAvailable)

theorem half_is_not_farming (n : Nat) : farmer n (2*n) = false := by simp [farmer]

structure Tier where
  contribution : Nat
  relevantBasis : List Nat
  /-- Latest qualifying acquisition of property or any direct or
      indirect ownership in the chain. Exceptions already applied. -/
  lastAcquisition : California.Date
  familyOwnershipBps : Nat
  familyAllocationBps : Nat
  oneYearFamilyHoldingOrLimitedToBasis : Bool
  familySubstantiallyAllCA : Bool
  historicReturnStatementAndInformation : Bool
  deriving Repr, ToJson, FromJson

def aboveMultiple (t : Tier) := decide (2*t.contribution > 5*t.relevantBasis.sum)

def family (state : Bool) (t : Tier) :=
  if state then t.familySubstantiallyAllCA else
    9000 ≤ t.familyOwnershipBps && 9000 ≤ t.familyAllocationBps &&
      t.oneYearFamilyHoldingOrLimitedToBasis

def aged (t : Tier) (donated : California.Date) :=
  decide ((ISO.afterMonths t.lastAcquisition 36).stamp ≤ donated.stamp)

def admitted (state : Bool) (date : California.Date) (historic : Bool) (t : Tier) :=
  !aboveMultiple t ||
    (if historic then t.historicReturnStatementAndInformation else aged t date || family state t)

theorem historic_exception (ca : Bool) (d : California.Date) (t : Tier)
    (large : aboveMultiple t) :
    admitted ca d true t = t.historicReturnStatementAndInformation ∧
      (admitted ca d false t = true ↔ aged t d = true ∨ family ca t = true) := by
  simp [admitted,large]

theorem multiple_is_strict (ca h : Bool) (d : California.Date) (t : Tier)
    (boundary : 2*t.contribution = 5*t.relevantBasis.sum) :
    admitted ca d h t = true := by simp [admitted,aboveMultiple,boundary]

structure Preservation where
  date : California.Date
  land : Land
  tiers : List Tier
  claimed : Nat
  paid500WithFederalReturn : Bool
  fmvContribution : Nat
  credits47LastFive : Nat
  buildingValue : Nat
  deriving Repr, ToJson, FromJson

def validLand (p : Preservation) :=
  p.date.valid2025 && p.claimed ≤ p.fmvContribution && (p.credits47LastFive == 0 || p.buildingValue > 0) &&
    p.tiers.all (fun t => t.lastAcquisition.valid && t.lastAcquisition.stamp ≤ p.date.stamp &&
      !t.relevantBasis.isEmpty && t.familyOwnershipBps ≤ 10000 && t.familyAllocationBps ≤ 10000)

def historic (p : Land) := match p.purpose with | .historicBuilding b => b | _ => false

def permitted (ca : Bool) (p : Preservation) :=
  qualifies p.land && (!needsFee ca p.land p.claimed || p.paid500WithFederalReturn) &&
    p.tiers.all (admitted ca p.date (historic p.land))

def netLand (p : Preservation) :=
  p.claimed - rehabReduction p.fmvContribution p.credits47LastFive p.buildingValue

def conservationAllowance (ca : Bool) (p : Preservation) : Nat :=
  if permitted ca p then netLand p else 0

theorem every_tier (ca : Bool) (p : Preservation) (t : Tier) (inside : t ∈ p.tiers)
    (denied : admitted ca p.date (historic p.land) t = false) :
    conservationAllowance ca p = 0 := by
  have bad : ¬ permitted ca p = true := by
    simp only [permitted,Bool.and_eq_true,List.all_eq_true]; grind
  simp [conservationAllowance,bad]

structure BeforeLimits where
  federal : Nat
  california : Nat
  deriving Repr, DecidableEq, ToJson

def compareLand (p : Preservation) : Except String BeforeLimits :=
  if !validLand p then .error "Review deed, relevant basis, ages, pass-through tiers and §47 credits"
  else .ok ⟨conservationAllowance false p,conservationAllowance true p⟩

def landSample (over : Bool) : Preservation :=
  let land := Land.mk .perpetualUseRestriction .governmentOrPublicVI .relativelyNaturalHabitat
    true false false false false false false
  let amount := if over then 50001 else 50000
  let t := Tier.mk amount [19000,1000] ⟨2024,9,1⟩ 0 0 false false false
  ⟨⟨2025,10,23⟩,land,[t],amount,false,amount,0,0⟩

end TaxLaw.Charity
