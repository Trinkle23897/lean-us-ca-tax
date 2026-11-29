import TaxLaw.DisasterCompensation
namespace TaxLaw.ExclusionLaw
open Lean
open Disaster
deriving instance Repr, ToJson, DecidableEq for Documentation, Eligibility

-- County, address and business nexus refer to the incident, or to
-- the damaged area for the general section. Both expense fields
-- refer to the fire identified by the same settlement payment.
def Requirements (co : Bool) (r : Route) (x : Claim) : Prop :=
 let real := x.ownershipOfRealProperty ∨ (co=false ∧ x.residence)
 let within := x.applicableCounty ∈ counties x.incident
 let nexus := real ∨ x.placeOfBusiness
 let legacy := x.expensesPaid ∧ x.expensesIncurred ∧ within
 let fire := x.expensesPaid ∨ x.expensesIncurred
 let utility := fire ∧ nexus ∧ within ∧ x.source=.pgeOrSubsidiary ∧
   2020≤x.taxYear ∧ x.taxYear<2028
 x.relatesToCAFire ∧ match r with
 | .trust => legacy ∧ real ∧ x.source=.fireVictimsTrust8053 ∧ x.taxYear<2028 ∧
   x.incident ∈ [.butte2015,.northBay2017,.camp2018]
 | .edison => legacy ∧ nexus ∧ x.source=.southernCaliforniaEdison ∧ x.taxYear<2027 ∧
   x.incident ∈ [.thomas2017,.woolsey2018]
 | .general => fire ∧ nexus ∧ x.inDamagedArea ∧ x.source≠.notEntitySettlement ∧
    x.governorEmergencyOrStaffordEmergencyOrMajor ∧ 2021≤x.taxYear ∧ x.taxYear<2030
 | .kincade => utility ∧ x.incident=.kincade2019
 | .zogg => utility ∧ x.incident=.zogg2020

theorem grounds_for_settlement (co : Bool) (r : Route) (x : Claim) :
  qualifies co r x ↔ Requirements co r x := by
 cases r <;> simp [Requirements,qualifies,oldClaim,pgeClaim,personOrOwner,settled] <;> grind

def letter (co : Bool) (r : Route) (x : Claim) :=
 if qualifies co r x then some (determine co r x) else none

def Entitled (co : Bool) (r : Route) (x : Claim) (v : Eligibility) : Prop :=
 Requirements co r x ∧ v.excluded=x.amount ∧
 (v.specialOneYearWindowForPreenactmentBarredRefunds ↔ r=.trust ∨ r=.edison) ∧
 (match r with
 | .trust => v.requiredInformation=.annualListToFTBOnRequest ∧ v.repealStamp=20280101
 | .edison => v.repealStamp=20271201 ∧
      (if co ∧ x.incident=.woolsey2018 then
       v.requiredInformation=.woolseyCorporateDocumentationTextNeedsReview
       else v.requiredInformation=.prescribedSettlementProofToFTBOnRequest)
 | .general => v.repealStamp=20301201 ∧ v.requiredInformation=
      .prescribedSettlementProofToFTBOrClaimantAndTaxpayerMustProvideInformationOnRequest
 | .kincade | .zogg => v.requiredInformation=.prescribedSettlementProofToFTBOnRequest ∧
    v.repealStamp=20281201)
theorem applicable_letter (co : Bool) (r : Route) (x : Claim) (v : Eligibility) :
 letter co r x = some v ↔ Entitled co r x v := by
 simp [letter,Entitled,← grounds_for_settlement]
 cases v; cases r <;> simp [determine] <;> grind

theorem all_settlement_routes (co : Bool) (r : Route) (x : Claim) :
 r ∈ routes co x ↔ Requirements co r x := by
 have idx : r ∈ [Route.trust,.edison,.kincade,.zogg,.general] := by cases r <;> simp
 simp [routes,idx,grounds_for_settlement]

theorem no_stacking (co : Bool) (r : Route) (x : Claim) (h : Requirements co r x) :
 excludedCA co x = x.amount :=
 only_once co x r ((all_settlement_routes co r x).mpr h)

theorem none_claimed (co : Bool) (x : Claim) (h : ∀ r, ¬Requirements co r x) :
 excludedCA co x = 0 := by
 have e : routes co x = [] := by
   cases eq : routes co x with
   | nil => rfl
   | cons a tail => exact False.elim (h a ((all_settlement_routes co a x).mp (by simp [eq])))
 simp [excludedCA,e]

def incidentFacts (r : Route) : Claim :=
 let (incident,county,source) : Incident × String × Origin := match r with
 | .trust => (.camp2018,"Butte",.fireVictimsTrust8053)
 | .edison => (.woolsey2018,"Ventura",.southernCaliforniaEdison)
 | .kincade => (.kincade2019,"Sonoma",.pgeOrSubsidiary)
 | .zogg => (.zogg2020,"Tehama",.pgeOrSubsidiary)
 | .general => (.other,"Los Angeles",.otherSettlement)
 ⟨2025,incident,county,true,true,true,true,false,false,true,true,source,30000⟩
def unpaid (r : Route) : Claim := {incidentFacts r with expensesPaid:=false}
end TaxLaw.ExclusionLaw
