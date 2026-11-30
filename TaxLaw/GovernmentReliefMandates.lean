import TaxLaw.ArtMadeByMembers
import TaxLaw.AdaptiveVehiclesAndFacilityGifts
namespace TaxLaw.SaleExemptionsLaw
open Lean
open California
inductive Official where
 | equalization | cdtfa | finance | other
 deriving DecidableEq,Repr,ToJson,FromJson

inductive Mandate where
 | emergencyTimberEquipmentRuleOrRevision
 | estimateUnder7102a1a2Or7104_2
 | prescribeDigitalAlternativeFormsOrCertificates
 | originalAnnualProjection (fromYear throughYear : Nat)
 deriving Repr,ToJson,FromJson

structure FiscalQuestion where
 date : Date
 body : Official
 task : Mandate
 deriving Repr,ToJson,FromJson

inductive Power where
 | noAuthorityHere | discretion | mustUseZeroMotorFuelRevenue | estimatesDueForEachCoveredYear
 deriving Repr,ToJson,DecidableEq

def competence (g : FiscalQuestion) : String × Bool × Power :=
 match g.task with
 | .emergencyTimberEquipmentRuleOrRevision =>
      ("6356.6",g.body == .equalization,.discretion)
 | .estimateUnder7102a1a2Or7104_2 =>
      ("6357.7",g.date.stamp≥20100701 && (g.body == .equalization || g.body == .finance),
           .mustUseZeroMotorFuelRevenue)
 | .prescribeDigitalAlternativeFormsOrCertificates =>
      ("6372",g.date.year≥2027 && g.body == .cdtfa,.discretion)
 | .originalAnnualProjection first last =>
      ("6377.1",g.body == .finance && first≤last && 2014≤first && last≤2030,
         .estimatesDueForEachCoveredYear)

def agencyRole (k : String) (g : FiscalQuestion) :=
 let row := competence g
 if g.date.valid && row.1 == k then some (if row.2.1 then row.2.2 else .noAuthorityHere) else none

theorem responsible_agency (k : String) (x : FiscalQuestion) (v : Power) :
 agencyRole k x=some v ↔ x.date.valid ∧ k=(competence x).1 ∧
    (((competence x).2.1 ∧ v=(competence x).2.2) ∨
     (¬(competence x).2.1 ∧ v = .noAuthorityHere)) := by
 simp [agencyRole];grind

/-! Both medical and family facilities have statutory paths. This
input tests the project and supplies under §6369.7(b); purchase
dates and the retailer's certificate are tested in suppliesForGift. -/
inductive SiteOfGift where
 | caMilitaryBaseMedical | caMilitaryBaseTemporaryHousingForPatientsFamilies
 | caVeteransCenter | caVeteransCenterTemporaryHousingForPatientsFamilies
 | other
 deriving DecidableEq, Repr,ToJson,FromJson

structure BuildingProject where
 charity : Organization
 site : SiteOfGift
 constructsUnderFederalGift2601Or8301 : Bool
 purchaserIsOrganizationOrItsContractBuilderOrSubcontractor : Bool
 necessaryToConstructAndEquip : Bool
 includedInCompletedSite : Bool
 transferredByStatutoryGift : Bool
 deriving Repr,ToJson,FromJson

def buildingGrant (x : BuildingProject) :=
 cThree x.charity && x.site != .other && x.constructsUnderFederalGift2601Or8301 &&
 x.purchaserIsOrganizationOrItsContractBuilderOrSubcontractor &&
 x.necessaryToConstructAndEquip && x.includedInCompletedSite && x.transferredByStatutoryGift

theorem supplies_must_stay (x : BuildingProject) (b : Bool) :
 some (buildingGrant x)=some b ↔
 (b ↔ cThree x.charity ∧ x.site≠.other ∧ x.constructsUnderFederalGift2601Or8301 ∧
    x.purchaserIsOrganizationOrItsContractBuilderOrSubcontractor ∧ x.necessaryToConstructAndEquip ∧
    x.includedInCompletedSite ∧ x.transferredByStatutoryGift) := by
 rw [Option.some.injEq,Bool.eq_iff_iff]
 simp [buildingGrant,and_assoc,iff_comm]

def veteransBuild (toolReturnedToBuilder : Bool) : BuildingProject :=
 ⟨(artsCenter false).seller,.caVeteransCenter,true,true,true,!toolReturnedToBuilder,true⟩
end TaxLaw.SaleExemptionsLaw
