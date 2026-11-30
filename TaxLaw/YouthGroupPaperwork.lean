import TaxLaw.ReliefForNonprofitSales
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Products
/-! Named programs in §6361(b)(3) form a closed type. -/
inductive YouthLeague where
 | littleLeague | bobbySox | boyScouts | cubScouts | girlScouts | campfire
 | ymca | ywca | ffa | fha | fourH | deca | fbla | vocationalIndustrialClubs
 | collegiateYoungFarmers | boysClubs | girlsClubs | specialOlympics
 | ayso | cysaNorth | cysaSouth | popWarner
 deriving Repr, ToJson, FromJson

inductive YouthGroup where
 | named (which : YouthLeague)
 | nonprofit (qualifies501c supervisedYouthSportOrCitizenshipPrimary nondiscriminatory : Bool)
 | publicSchoolGroup (affiliatedOrSponsored publicElementarySecondaryOrVocational
      kindergartenThroughUndergradOrPart operatedByStateOrLocalGovernment : Bool)
 | privateSchoolGroup (affiliatedOrSponsored nonprofit gradesCovered
      stateEducationQualified meetsPrivateSchoolRulesOn19900101 nondiscriminatory : Bool)
 deriving Repr, ToJson, FromJson

def isGroup : YouthGroup → Bool
 | .named _ => true
 | .nonprofit a b c => a && b && c
 | .publicSchoolGroup a b c d => a && b && c && d
 | .privateSchoolGroup a b c d e f => a && b && c && d && e && f

structure EventSale where
 club : YouthGroup
 foodOrNonalcoholicBeverage : Bool
 memberMade : Bool
 directlyAtEventOrScheduledLeagueStand : Bool
 storeOrMobileRetailOrdinarilyLicensed : Bool
 exclusiveProfitUse : Bool
 deriving Repr, ToJson, FromJson

def clubSale (s : EventSale) :=
 Seller.youth (isGroup s.club) (s.foodOrNonalcoholicBeverage || s.memberMade)
   (s.directlyAtEventOrScheduledLeagueStand && !s.storeOrMobileRetailOrdinarilyLicensed) s.exclusiveProfitUse

def eventOutcome (s : EventSale) := (charity (clubSale s)).effect

theorem at_the_event (s : EventSale) (e : Effect) :
 some (eventOutcome s)=some e ↔
 e = if isGroup s.club ∧ (s.foodOrNonalcoholicBeverage ∨ s.memberMade) ∧
        s.directlyAtEventOrScheduledLeagueStand ∧ ¬s.storeOrMobileRetailOrdinarilyLicensed ∧ s.exclusiveProfitUse
     then .consumer else .noGrant := by
 simp [eventOutcome,clubSale,charity,on,and_assoc] <;> grind

def booth (licensedOutlet : Bool) : EventSale :=
 ⟨.named .littleLeague,true,false,true,licensedOutlet,true⟩
end TaxLaw.SaleExemptionsLaw
