import TaxLaw.WordsAdoptedFromCongress
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (TaxPart Eligible Status)
inductive CorporateRoute where
 | corporation | professional13400 | trust23701d | underCourtOrAssignment
 | nonbankAssociation | nonprofitNonbank (performs borrows owns : Bool)
 | oldTrust (conveyedBeyondConservationPeriodicPaymentsOrSecurity : Bool)
 | modernBusinessTrustOrEntityClassifiedAssociation
 | exercisesHereLLC (classifiedAssociation : Bool)
 | other
 deriving DecidableEq,Repr,ToJson,FromJson
structure Classified where
 underChapter : TaxPart
 organization : CorporateRoute
 yearBegins : Nat
 expresslyExemptUnderPartOrConstitution : Bool
 deriving Repr,ToJson,FromJson
def ch3 (u : Classified) := u.underChapter == .ch3
def addedCorporation (u : Classified) :=
 match u.organization with
 | .oldTrust b => b && ch3 u && u.yearBegins<1997
 | .modernBusinessTrustOrEntityClassifiedAssociation => ch3 u && u.yearBegins≥1997
 | .nonprofitNonbank a b c => ch3 u && (a || b || c)
 | .nonbankAssociation => ch3 u
 | .exercisesHereLLC b => b && (u.underChapter == TaxPart.ch2)
 | .other => false
 | _ => true
/-- Includes qualifies the listed entity. An express exemption is
    separately reported and is never lost by meeting another route. -/
def listedBusiness (u : Classified) :=
 if u.expresslyExemptUnderPartOrConstitution then some false else provenIf (addedCorporation u)
theorem no_tax_by_inclusion (u : Classified) (v : Bool) :
 listedBusiness u=some v ↔
  (u.expresslyExemptUnderPartOrConstitution ∧ v=false) ∨
  (¬u.expresslyExemptUnderPartOrConstitution ∧ v=true ∧
   (u.organization∈[.corporation,.professional13400,.trust23701d,.underCourtOrAssignment] ∨
    (u.underChapter=.ch2 ∧ u.organization=.exercisesHereLLC true) ∨
    (u.underChapter=.ch3 ∧ (u.organization=.nonbankAssociation ∨
      (∃ a b c, u.organization=.nonprofitNonbank a b c ∧ (a ∨ b ∨ c)) ∨
      (u.yearBegins<1997 ∧ u.organization=.oldTrust true) ∨
      (u.yearBegins≥1997 ∧ u.organization=.modernBusinessTrustOrEntityClassifiedAssociation))))) := by
  cases k:u.organization <;>simp [listedBusiness,provenIf,addedCorporation,ch3,k] <;>grind

structure PriorAssociation where
  first1997OrLater : Nat
  federalTreatmentConsistentMay1_2014Regs : Conform.Form
  classifiedAsCaliforniaCorporationIncomeYears : List Nat
  nexusIncomeOrOwner1992Through1996 : Bool
  validElectionOfSameClassification : Bool
  sectionNumber : String
  deriving Repr,ToJson,FromJson
def covered (p : PriorAssociation) : Eligible :=
 ⟨p.federalTreatmentConsistentMay1_2014Regs,p.classifiedAsCaliforniaCorporationIncomeYears.any
    (fun y => 1992≤y && y<1997),p.nexusIncomeOrOwner1992Through1996,p.validElectionOfSameClassification,
    p.sectionNumber⟩
def held (p : PriorAssociation) :=
 p.nexusIncomeOrOwner1992Through1996 ∧ ¬p.validElectionOfSameClassification ∧
    ∃ y∈p.classifiedAsCaliforniaCorporationIncomeYears, 1992≤y ∧ y<1997
def association (p : PriorAssociation) : Option (Status × Bool) :=
 if p.first1997OrLater≥1997 then some (Conform.status (covered p),false) else none
theorem federal_and_separate (p : PriorAssociation) (v : Status × Bool) :
 association p=some v ↔ p.first1997OrLater≥1997 ∧ v.1.purpose=p.sectionNumber ∧
   (held p → v.1.recognized=.corporate) ∧
   (¬held p → v.1.recognized=p.federalTreatmentConsistentMay1_2014Regs) ∧
   (v.1.generallySeparate=true ↔ v.1.recognized≠.ignored) ∧
   (v.1.separateForPurpose=true ↔ v.1.generallySeparate ∨
      p.sectionNumber∈["17941","17942","18633.5","17039","23036"]) ∧
   v.2=false := by
 have whenHeld : Conform.carryClass (covered p)=true ↔ held p := by
    simp [Conform.carryClass,covered,held];grind
 rcases v with ⟨⟨m,g,h,e⟩,c⟩
 cases k:Conform.carryClass (covered p) <;>
   simp only [association,Conform.status,Conform.entityClass,k,Bool.false_eq_true,ite_false,ite_true]
   <;>simp [k] at whenHeld <;>
   simp [covered,Conform.separateFor,whenHeld] <;>grind
end TaxLaw.ConstructionLaw
