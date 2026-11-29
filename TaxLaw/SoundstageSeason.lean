import TaxLaw.StudioWorkObligations
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives (Soundstage Program maintenance filmBase soundTestIn)
deriving instance Repr,ToJson,FromJson for Soundstage

structure CertifiedStudio where
  stagesHere : Nat
  continuousCalendarYears : Nat
  actualConstruction : Nat
  permitAfterEffectiveDate : Bool
  coveredCompetesGrantToAffiliateOrSelf : Bool
  work : FilmConstruction
  compliantThroughProject : Bool
  deriving Repr,ToJson,FromJson

def studioPeriod (x : CertifiedStudio) :=
   if x.stagesHere>0 && x.continuousCalendarYears>0 && x.continuousCalendarYears≤5 &&
      x.actualConstruction≥25000000 && x.permitAfterEffectiveDate &&
      !x.coveredCompetesGrantToAffiliateOrSelf && constructionTests x.work && x.compliantThroughProject
   then 5 else 0

theorem project_certifiable (x : CertifiedStudio) (v : Nat) :
    some (studioPeriod x)=some v ↔ Rules.Clauses
      (0<x.stagesHere ∧ x.continuousCalendarYears≥1 ∧ x.continuousCalendarYears≤5 ∧
       x.actualConstruction≥25000000 ∧ x.permitAfterEffectiveDate ∧ constructionTests x.work ∧ x.compliantThroughProject)
      x.coveredCompetesGrantToAffiliateOrSelf 0 5 0 v := by
   simp [studioPeriod,Rules.Clauses];grind

structure Season where
   studio : Soundstage
   yearBeginning : Nat
   role : Incentives.Origin
   pictureAndFinalReportAccepted : Bool
   episodes : Nat
   workforceFinding : Bool
   excludedWageFinding : Bool
   statewideOtherAllocations : Nat
   deriving Repr,ToJson,FromJson

def seasonLimit (x : Season) :=
  if x.yearBeginning<2025 then max 12000000 (750000*x.episodes)
  else max 21000000 (1300000*x.episodes)

def certifiedScreen (x : Season) :=
   let s := x.studio
   s.inStageBP≤10000 && s.commonOwnershipBP≤10000 && s.qualifyingMaintenanceBP≤10000 &&
   2022≤x.yearBeginning && x.yearBeginning<2032 && s.allocationDate.valid &&
   x.statewideOtherAllocations+s.periodAllocatedBeforeFringeTest≤150000000 &&
   s.periodAllocatedBeforeFringeTest≤seasonLimit x

def adjustedFilmingRate (x : Season) :=
   filmBase (if x.studio.allocationDate.stamp<20250701 then .third else .fourth) x.role +
   (if x.workforceFinding then 2 else 0) + (if x.excludedWageFinding then 2 else 0)

/-- The allocated amount already reflects cost caps, points and territory
    uplifts. The annual maintenance gate reduces that amount, separately. -/
def stageAward (x : Season) : Option (Nat × Nat × Nat) :=
   if !certifiedScreen x then none
   else if !x.pictureAndFinalReportAccepted || !soundTestIn x.yearBeginning x.studio then
      some (seasonLimit x,0,0)
   else some (seasonLimit x,adjustedFilmingRate x,
       maintenance x.studio.qualifyingMaintenanceBP x.studio.periodAllocatedBeforeFringeTest)

def MeetsSeason (x : Season) : Prop :=
   let s := x.studio
   s.allocationDate.valid ∧ x.pictureAndFinalReportAccepted ∧ s.certifiedPlanReportAndFacility ∧
   s.inStageBP≥5000 ∧ s.qualifyingStageWages≥5000000 ∧
     (x.yearBeginning<2025 → s.commonOwnershipBP>5000 ∨ s.leaseYears≥10)

theorem maintenance_tiers (x : Season) (v : Nat × Nat × Nat) :
    stageAward x=some v ↔ certifiedScreen x ∧ v.1=seasonLimit x ∧
     let s := x.studio
     ((¬MeetsSeason x ∧ v.2=(0,0)) ∨
      (MeetsSeason x ∧ v.2.1=adjustedFilmingRate x ∧
       v.2.2=(if s.qualifyingMaintenanceBP<7500 then 0
         else if s.qualifyingMaintenanceBP<9000 then (s.periodAllocatedBeforeFringeTest+1)/2
         else s.periodAllocatedBeforeFringeTest))) := by
  have ok : (x.pictureAndFinalReportAccepted && soundTestIn x.yearBeginning x.studio) ↔ MeetsSeason x := by
    simp [MeetsSeason,soundTestIn];grind
  obtain ⟨a,b,c⟩:=v
  simp [stageAward,maintenance,DRD.ratio,←ok];grind

def studioCase : CertifiedStudio := ⟨1,5,25000000,true,false,buildingWork false true,true⟩
def episode (y bp : Nat) : Season :=
  ⟨⟨⟨y,7,1⟩,true,5000,5000000,100,2,bp,8900000⟩,y,.laterRelocation,true,18,true,false,140000000⟩

theorem ownership_requirement_changes :
    stageAward (episode 2024 9000)=some (13500000,0,0) ∧
    stageAward (episode 2025 9000)=some (23400000,37,8900000) := by decide +kernel
end TaxLaw.StateCreditLaw
