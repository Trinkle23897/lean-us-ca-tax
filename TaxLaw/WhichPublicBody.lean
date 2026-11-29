import TaxLaw.PartsAndChapters
namespace TaxLaw.ConstructionLaw
open Lean
inductive Organization where
  | ftb | equalization | other
  deriving Repr,DecidableEq,ToJson
def boardNamed (term : String) : Option Organization :=
 if term="Franchise Tax Board" then some .ftb
 else if term="Board" then some .equalization
 else none

theorem agency_distinct (s : String) (v : Organization) :
 boardNamed s=some v ↔
   (s="Board" ∧ v=.equalization ∧ Conform.agency s=some "State Board of Equalization") ∨
   (s="Franchise Tax Board" ∧ v=.ftb ∧
    Conform.agency s=some "FTB under Gov. Code title 2 division 3 part 10") := by
  unfold boardNamed;split
  · simp_all [Conform.agency,eq_comm]
  · split <;> simp_all [Conform.agency,eq_comm]
structure Representation where
 calledFranchiseTaxCounselInstead : Bool
 attorney : Bool
 employedOrAppointedByFTB : Bool
 approvedByAttorneyGeneral : Bool
 supervisedByAttorneyGeneral : Bool
 deriving Repr,ToJson,FromJson
def lawyer (company : Bool) (q : Representation) : Option Bool :=
 if company && q.calledFranchiseTaxCounselInstead then none else
 some (Conform.qualifiedCounsel q.employedOrAppointedByFTB q.attorney
          q.approvedByAttorneyGeneral q.supervisedByAttorneyGeneral)
theorem two_names (company : Bool) (q : Representation) (v : Bool) :
 lawyer company q=some v ↔ (¬company ∨ ¬q.calledFranchiseTaxCounselInstead) ∧
   (v=true ↔ q.employedOrAppointedByFTB ∧ q.attorney ∧ q.approvedByAttorneyGeneral ∧
       q.supervisedByAttorneyGeneral) := by
  simp only [lawyer,Conform.qualifiedCounsel];grind
def withholding (requiredToDeductAndWithhold18662 : Bool) := requiredToDeductAndWithhold18662
theorem obligation_controls (s : Bool) (v : Bool) :
    some (withholding s)=some v ↔ (v=true ↔ s=true) := by unfold withholding;grind

def provenIf (route : Bool) : Option Bool := if route then some true else none
theorem positive_only (h v : Bool) :
   provenIf h=some v ↔ h=true ∧ v=true := by cases h <;> cases v <;> decide

inductive Force where
 | coastGuard | regularUniformed | reserveUniformed | unlisted
 deriving DecidableEq,Repr,ToJson,FromJson
structure Service where
 force : Force
 defenseArmyNavyOrAirForceSecretary : Bool
 commissionedOrPersonnelBelow : Bool
 deriving Repr,ToJson,FromJson
def military (x : Service) : Option (Bool × Option Bool) :=
 if Conform.armed (x.force == .coastGuard) ([Force.regularUniformed,.reserveUniformed].contains x.force)
     x.defenseArmyNavyOrAirForceSecretary then some (true,provenIf x.commissionedOrPersonnelBelow)
 else none
theorem forces_and_members (x : Service) (v : Bool × Option Bool) :
 military x=some v ↔ (x.force=.coastGuard ∨
    ((x.force=.regularUniformed ∨ x.force=.reserveUniformed) ∧ x.defenseArmyNavyOrAirForceSecretary)) ∧
    v.1=true ∧ v.2=(if x.commissionedOrPersonnelBelow then some true else none) := by
 cases v; simp [military,Conform.armed,provenIf];grind
end TaxLaw.ConstructionLaw
