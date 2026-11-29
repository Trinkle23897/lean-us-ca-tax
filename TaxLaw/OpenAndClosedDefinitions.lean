import TaxLaw.WhichPublicBody
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (Person Capacity Venture SpecialEntity TaxPart Place)
deriving instance Repr,ToJson,FromJson for Person,Capacity,Venture,SpecialEntity,Place
def personalTaxpayer (x : Person × Bool) := provenIf (Conform.listedTaxpayer x.1 x.2)
theorem partnerships_included (x : Person × Bool) (v : Bool) :
 personalTaxpayer x=some v ↔
   (x.1=.partnership ∨ (x.2 ∧ x.1∈[.natural,.fiduciary,.estate,.trust])) ∧ v=true := by
 simp [personalTaxpayer,positive_only,Conform.listedTaxpayer]
def firmTaxpayer (x : TaxPart × Bool) := x.2 && Conform.companyChapters x.1
theorem subject_to_company_tax (x : TaxPart × Bool) (v : Bool) :
 some (firmTaxpayer x)=some v ↔ (v=true ↔ x.2 ∧ x.1∈[.ch2,.ch2_5,.ch3]) := by
 simp [firmTaxpayer,Conform.companyChapters];grind
def individual (naturalPerson : Bool) := naturalPerson
theorem natural (x v : Bool) :
 some (individual x)=some v ↔ (v=true ↔ x=true) := by unfold individual;grind
def listed (x : Person) := provenIf ([Person.natural,.fiduciary,.partnership,.llc,.corporation].contains x)
theorem inclusion_open (x : Person) (v : Bool) :
 listed x=some v ↔ x∈[.natural,.fiduciary,.partnership,.llc,.corporation] ∧ v=true := by
  simp [listed,positive_only]
/-- An 'other' individual or body corporate can act in fiduciary capacity. -/
def fiduciary (x : Capacity × Bool) := x.1 != .other || x.2
theorem actual_capacity (x : Capacity × Bool) (v : Bool) :
 some (fiduciary x)=some v ↔ (v=false ↔ x.1=.other ∧ ¬x.2) := by
  simp [fiduciary];grind
def partner (x : Venture) :=
 if Conform.unincorporatedVenture x || x.treatedAs == .partnership then
   some (true,provenIf (Conform.capitalPartner x)) else none
theorem gifted_interest (x : Venture) (v : Bool × Option Bool) :
 partner x=some v ↔
    (x.treatedAs=.partnership ∨ (x.unincorporated ∧ x.carriesVenture ∧
        x.treatedAs∉[.estate,.trust,.corporation])) ∧ v.1=true ∧
    v.2=provenIf (x.memberOrPartner || (x.ownsCapitalInterest && x.capitalMaterial)) ∧
    partner {x with acquiredByGift:=true}=partner {x with acquiredByGift:=false} := by
  have same : partner {x with acquiredByGift:=true}=partner {x with acquiredByGift:=false} := rfl
  simp only [same,and_true]
  cases v; simp [partner,Conform.capitalPartner,Conform.unincorporatedVenture,provenIf];grind
def alsoCorporation (x : SpecialEntity) := provenIf (Conform.additionalCompanies x)
theorem extra_entities (x : SpecialEntity) (v : Bool) :
 alsoCorporation x=some v ↔ x≠.other ∧ x≠.nonprofit false false false ∧ v=true := by
 cases x <;> simp [alsoCorporation,positive_only,Conform.additionalCompanies,
     Conform.actsOrBorrowsOrOwns] <;> grind
end TaxLaw.ConstructionLaw
