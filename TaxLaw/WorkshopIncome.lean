import TaxLaw.SupportYear
namespace TaxLaw.OrdinaryBase
open Lean
open PersonalCredit Lists
inductive Operator where
  | charity (both501aAnd501c3 : Bool)
  | statePossessionOrSubdivision | federal | districtOfColumbia | privateOther
  deriving Repr,ToJson,FromJson
def entitlement501 : Operator → Bool
  | .charity both => both
  | .privateOther => false
  | _ => true
structure Workshop where
  schoolForAlleviatingDisability : Bool
  operator : Operator
  medicalCareAvailabilityPrincipalReason : Bool
  incomeSolelyFromActivitiesIncidentToThatCare : Bool
  amount : Nat
  deriving Repr,ToJson,FromJson
def workshopSchool (w : Workshop) := w.schoolForAlleviatingDisability && entitlement501 w.operator
def disregard152 (d : Disability) (w : Workshop) :=
  permanent22 d && workshopSchool w && w.medicalCareAvailabilityPrincipalReason &&
  w.incomeSolelyFromActivitiesIncidentToThatCare
theorem patient_purpose (d : Disability) (w : Workshop)
    (a : permanent22 d) (b : workshopSchool w) :
    Lists.read (.logic .allOf) [52,53] (evidenceFor
      [(52,w.medicalCareAvailabilityPrincipalReason),(53,w.incomeSolelyFromActivitiesIncidentToThatCare)]) =
      .resolved (.test (.condition (disregard152 d w))) := by
  evaluate_group; simp [disregard152,a,b]

def qualifyingRelative (r : Relative) :=
  r.listedRelationOrLawfulFullYearHousehold && gross152 r < 5200 &&
    (2*r.shares.mine>r.shares.total || multiple r.shares) && !r.qualifyingChildOfAnyTaxpayer
theorem relative_tests (r : Relative) :
    Lists.read (.logic .allOf) [33,34,35,36] (evidenceFor
      [(33,r.listedRelationOrLawfulFullYearHousehold),(34,gross152 r < 5200),
       (35,2*r.shares.mine>r.shares.total || multiple r.shares),(36,!r.qualifyingChildOfAnyTaxpayer)]) =
      .resolved (.test (.condition (qualifyingRelative r))) := by
  evaluate_group; simp [qualifyingRelative,Bool.and_assoc]
theorem parent_program (r : Relative) :
    qr r ↔ !r.dependentFiler ∧ !r.filedJointExceptSolelyForRefund ∧
      r.nationalityResidenceOrEligibleAdoption ∧ fullSupport r.shares ∧ qualifyingRelative r := by
  simp [qr,qualifyingRelative]; grind

-- A support ledger lists every person exactly once, including the
-- supported person's own funds spent. No identity numbers are used.
structure Elder where
  ordinaryGross : Nat
  disability : Disability
  workshop : Workshop
  contributions : Shares
  claimingWages : Nat
  verified70YearOldUSParentNotQCnoIndependentStatusOrCredit : Bool
  deriving Repr,ToJson,FromJson
def elderInput (x : Elder) : ParentClaim :=
  ⟨x.claimingWages, ⟨false,false,true,true,false,x.ordinaryGross+x.workshop.amount,
      disregard152 x.disability x.workshop,x.workshop.amount,x.contributions⟩,
    x.verified70YearOldUSParentNotQCnoIndependentStatusOrCredit⟩
theorem limited_exclusion (x : Elder) :
    gross152 (elderInput x).qualifyingRelative =
      x.ordinaryGross + (if disregard152 x.disability x.workshop then 0 else x.workshop.amount) ∧
    (5200 ≤ x.ordinaryGross → !qr (elderInput x).qualifyingRelative) ∧
    (elderInput x).qualifyingRelative.shares = x.contributions := by
  cases t : disregard152 x.disability x.workshop <;> simp [gross152,elderInput,t,qr] <;> omega

abbrev ElderResult := ParentReturn
def patientReturn (x : Elder) := claimParent (elderInput x)
def parentSchool (base : Nat) (medical : Bool) : Elder :=
  ⟨base,⟨true,true,false,12,true⟩,⟨true,.charity true,medical,true,1500⟩,
    ⟨25000,12500,[⟨7500,true,true⟩,⟨5000,false,false⟩]⟩,100000,true⟩
end TaxLaw.OrdinaryBase
