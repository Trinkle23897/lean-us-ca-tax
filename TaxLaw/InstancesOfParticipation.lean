import TaxLaw.ClassifyingPassiveIncome
namespace TaxLaw.BarrierLaw
open Lean
open Passive
structure RealEstate where
 first : Profession
 spouse : Profession
 joint : Bool
 qualifyingServiceCategoryAndOwnershipKnown : Bool
 electedAllUnder469c7 : Bool
 materialForProperSeparateOrElectedGroup : Work
 ownerDecisions : Bool
 leastBPWithSpouse : Nat
 factsAndLPStatusConfirmed : Bool
 deriving Repr,ToJson,FromJson
def validService (x : RealEstate) :=
 x.qualifyingServiceCategoryAndOwnershipKnown && x.factsAndLPStatusConfirmed &&
 validProfession x.first && validProfession x.spouse && x.leastBPWithSpouse≤10000
structure RentalStatus where
 testsAsProfessional : Bool
 testsTogetherUnderElection : Bool
 stillPassive : Bool
 activeNow : Bool
 deriving DecidableEq,Repr,ToJson
def qualifyRent (ca : Bool) (x : RealEstate) : Option RentalStatus :=
 let p:=professional ca x.joint x.first x.spouse
 let w:=x.materialForProperSeparateOrElectedGroup
 if validService x then some ⟨p,p && x.electedAllUnder469c7,
   isPassive true true p (participates w), active x.leastBPWithSpouse x.ownerDecisions w.limitedPartnershipOnly false⟩
 else none
def TheirStatus (ca : Bool) (x : RealEstate) (v : RentalStatus) :=
 let w:=x.materialForProperSeparateOrElectedGroup
 validService x ∧
 (v.testsAsProfessional ↔ ¬ca ∧ (meets x.first ∨ x.joint ∧ meets x.spouse)) ∧
 (v.testsTogetherUnderElection ↔ v.testsAsProfessional ∧ x.electedAllUnder469c7) ∧
 (¬v.stillPassive ↔ v.testsAsProfessional ∧ participates w) ∧
 (v.activeNow ↔ x.ownerDecisions ∧ x.leastBPWithSpouse≥1000 ∧ ¬w.limitedPartnershipOnly)
theorem one_spouse_separately (ca : Bool) (x : RealEstate) (v : RentalStatus) :
 qualifyRent ca x=some v ↔ TheirStatus ca x v:=by
 rcases v with ⟨a,b,c,d⟩
 have eqb (v w : Bool) : w=v ↔ (v=true ↔ w=true):=by cases v <;>cases w <;>decide
 simp [qualifyRent,TheirStatus,eqb a,eqb b,eqb c,eqb d,professional,isPassive,active]
 grind
def statuses (n : Nat) : RealEstate :=
 ⟨⟨78000,n,0,0⟩,⟨71000,21000,0,0⟩,true,true,true,work 21000 14000,true,1000,true⟩
theorem material_status (x : Work) (v : Bool) :
 some (participates x)=some v ↔
 (v=true ↔ x.specialFarming2032A ∨ x.minutes+x.spouse>30000 ∨
  ((eligibleHistory x).filter (fun y=>2015≤y)).length≥5 ∨
  (x.personalService ∧ (eligibleHistory x).length≥3) ∨
  (¬x.limitedPartnershipOnly ∧ additionalTests x)):=by
 rw [Option.some.injEq,Eq.comm,Bool.eq_iff_iff]
 simp [participates,participatesIn,commonIn,eligibleHistory,combined,or_assoc]
def isRental (x : Use) := if 0<x.den then some (rental x) else none
theorem short_or_service (x : Use) (v : Bool) :
 isRental x=some v ↔ x.den>0 ∧
 (v=false ↔ x.num≤7*x.den ∨ (x.significantServices ∧ x.num≤30*x.den) ∨
    x.extraordinaryServices ∨ incidental x ∨ x.customarilyAvailableNonexclusive ∨ x.providedInCapacityAsOwner) := by
 cases v <;>simp [isRental,rental] <;>grind
end TaxLaw.BarrierLaw
