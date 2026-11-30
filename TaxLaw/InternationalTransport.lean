import TaxLaw.RailroadReturns
import TaxLaw.ForeignCompany
namespace TaxLaw.CompanyGroupLaw
open Lean
open NonDomestic (Vessel Protection navigation traffic Traffic federalCarrier californiaCarrier)
deriving instance Repr,ToJson,FromJson for Traffic

/-- Assess reciprocity by category under §872(b)(6)-(8),
    including full and bareboat rentals and the residence exception.
    The attributed stock interests include §883(c)(3)(B),(4).
    §24321 supplies a local prohibition and grants no taxing power. -/
def interstateOperation (v : Vessel) : Option Protection := (navigation v).toOption

def qualifiedUS (x : Vessel) :=
  x.foreignCountryCorporation ∧ x.homeReciprocity ∧ x.federalDocumentationAndPeriodsSatisfied ∧
  (x.cfcAndRegulatoryOwnershipTest ∨ x.primarilyRegularlyTradedQualifyingMarket ∨
      x.otherIndividualOwnershipByValueBP<5000)
  deriving Decidable

def treatyCA (x : Vessel) :=
   x.foreignCountryCorporation ∧ x.vehicleRegisteredOrDocumentedInThatCountry ∧
   x.equivalentTreatyBasedNationalExemption ∧ x.noSubnationalIncomeTaxOnEquivalentUSCarrier
   deriving Decidable

theorem state_exemption_and_local_bar (x : Vessel) (v : Protection) :
   interstateOperation x=some v ↔ x.internationalPart≤x.incomeOfOperation ∧
   x.otherIndividualOwnershipByValueBP≤10000 ∧
   v.federalIncomeExempt=(if qualifiedUS x then x.internationalPart else 0) ∧
   v.stateIncomeExempt=(if treatyCA x then x.incomeOfOperation else 0) ∧
   (v.localCollectionForbiddenOnThatStateIncome ↔ treatyCA x) := by
  have us : federalCarrier x ↔ qualifiedUS x := by simp [federalCarrier,qualifiedUS,and_assoc,or_assoc]
  have ca : californiaCarrier x ↔ treatyCA x := by simp [californiaCarrier,treatyCA,and_assoc]
  rcases v with ⟨a,b,c⟩
  simp only [interstateOperation,navigation]
  split
  · simp [Except.toOption,traffic,us,ca]
    rw [Bool.eq_iff_iff (b:=c)];simp [ca];grind
  · simp_all [Except.toOption];grind

def trafficAmount : Traffic → Option Nat
  | .shipOrAircraft x => (interstateOperation x).map Protection.federalIncomeExempt
  | t => some (traffic t)

def transportGates (t : Traffic) (v : Nat) : Prop :=
  match t with
  | .shipOrAircraft x => x.internationalPart≤x.incomeOfOperation ∧
         x.otherIndividualOwnershipByValueBP≤10000 ∧ v=(if qualifiedUS x then x.internationalPart else 0)
  | .railroad reciprocal ownedCommon paidDays amount =>
         v=(if reciprocal ∧ ownedCommon ∧ paidDays≤90 then amount else 0)
  | .satellite designated us amount => v=(if designated ∧ us then amount else 0)

theorem international_or_temporary (x : Traffic) (v : Nat) :
   trafficAmount x=some v ↔ transportGates x v := by
  cases x with
  | shipOrAircraft p =>
     have us : federalCarrier p ↔ qualifiedUS p := by simp [federalCarrier,qualifiedUS,and_assoc,or_assoc]
     simp only [trafficAmount,interstateOperation,navigation]
     split <;> simp [Except.toOption,traffic,us,transportGates] <;> grind
  | railroad r c days amount => simp [trafficAmount,traffic,transportGates];grind
  | satellite f u amount => simp [trafficAmount,traffic,transportGates];grind

def portCarrier (subnationalTax : Bool) : Vessel :=
    {NonDomestic.carrier subnationalTax with incomeOfOperation:=120000,internationalPart:=85000}
end TaxLaw.CompanyGroupLaw
