import TaxLaw.CurrencySources
import TaxLaw.FiduciaryIncome
namespace TaxLaw.ReceiptsLaw
open Lean
open Listed
-- Study one portion of one trust for one year. The election fact
-- requires the timely original Form 541 in FTB's prescribed manner.
-- eligibleTo501c3 counts DNI actually or deemed distributed, including
-- under §§17752,17731. Zero DNI requires a separate interpretation.
inductive Shift where
 | outsideOwnerRule
 | byGrantor (income : Nat)
 | byResidentTrust
 deriving Repr,DecidableEq,ToJson
def burden (i : ING) : Option Shift :=
 if !ingCovered i then some .outsideOwnerRule
 else if i.eligibleTo501c3 > i.distributableNetIncome ||
   (i.distributableNetIncome == 0 && i.nongrantorState && i.timelyIrrevocableResidentElection541)
 then none else
   let a := deemedOwner i
   some (if a.residentNongrantorTreatment then .byResidentTrust else .byGrantor a.includedByGrantor)
def Roles (i : ING) (v : Shift) : Prop :=
 let c := i.year ≥ 2023 ∧ i.grantor ∧ i.incomplete2511 ∧ i.nongrantorFederal ∧ ¬i.charitableRemainder664
 let elected := i.nongrantorState ∧ i.timelyIrrevocableResidentElection541
 let cancelled := elected ∧ 9*i.distributableNetIncome ≤ 10*i.eligibleTo501c3
 (v = .outsideOwnerRule ↔ ¬c) ∧
 (c → i.eligibleTo501c3 ≤ i.distributableNetIncome ∧
  (elected → i.distributableNetIncome > 0) ∧
  (if cancelled then v = .byResidentTrust else v = .byGrantor i.incomeIfEntirelyGrantor))
theorem grantor_exception (i : ING) (v : Shift) :
  burden i = some v ↔ Roles i v := by
  simp [burden,Roles,ingCovered,ingRelief,deemedOwner,normal,charity];grind
theorem survives_election (i : ING) (d : Shift)
   (h : burden i = some d) (inScope : d ≠ .outsideOwnerRule) :
   ingCovered i = true ∧ (deemedOwner i).distributionsUnder17745 := by
   constructor
   · simp [burden] at h;grind
   · exact distribution_rule i
structure TrustAdministration where
 nongrantor : Bool
 allTaxedDueToFiduciaryOrBeneficiary17742 : Bool
 necessaryOrAppropriateRegulation : Bool
 guidanceForPurposeOf17082 : Bool
 deriving Repr,FromJson,ToJson
def administer (x : TrustAdministration) :=
 (x.nongrantor && x.allTaxedDueToFiduciaryOrBeneficiary17742,x.necessaryOrAppropriateRegulation,
  x.guidanceForPurposeOf17082)
-- Outputs are residence status, permission to issue regulations, and
-- permission to issue guidance exempt from Gov Code ch. 3.5.
theorem grant_of_authority (x : TrustAdministration) (v : Bool × Bool × Bool) :
 some (administer x) = some v ↔
  (v.1 = true ↔ x.nongrantor ∧ x.allTaxedDueToFiduciaryOrBeneficiary17742) ∧
  v.2.1 = x.necessaryOrAppropriateRegulation ∧ v.2.2 = x.guidanceForPurposeOf17082 := by
  rcases v with ⟨a,b,c⟩;simp [administer];grind

deriving instance Repr,ToJson,FromJson for EntityRule,Member
deriving instance Repr,ToJson for Route
inductive Group where
 | subS | subM | excessInclusion
 deriving DecidableEq
def within : Group → EntityRule → Bool
 | .subS,r => r == .s || r == .after1371f
 | .subM,r => [.m,.exempt852b5,.gain852b3D,.report852g1A].contains r
 | .excessInclusion,r => r == .cares2303a2C || r == .ira10101a4Bii
def reference (g : Group) (r : EntityRule) : Option Route :=
 if within g r then some (subchapter r) else none
def Choose (g : Group) (r : EntityRule) (out : Route) : Prop :=
 match out with
 | .federalSubjectToOverrides => (g = .subS ∧ r = .s) ∨ (g = .subM ∧ r = .m)
 | .inapplicable => (g = .subS ∧ r = .after1371f) ∨ (g = .subM ∧ r = .gain852b3D) ∨
        (g = .excessInclusion ∧ (r = .cares2303a2C ∨ r = .ira10101a4Bii))
 | .state17145 => g = .subM ∧ r = .exempt852b5
 | .state17145a => g = .subM ∧ r = .report852g1A
theorem each_reference (g : Group) (r : EntityRule) (v : Route) :
 reference g r = some v ↔ Choose g r v := by
 cases g <;> cases r <;> cases v <;> simp [reference,within,subchapter,Choose]
def recognizedLLC (m : Member) : Bool × Int :=
 (shares m,if shares m then m.chapter10 else 0)
theorem either_interest (x : Member) (v : Bool × Int) :
 some (recognizedLLC x) = some v ↔
 (v.1 = true ↔ x.statePartnership ∧ (x.membership ∨ x.economic)) ∧
 v.2 = (if v.1 then x.chapter10 else 0) := by
 cases v;simp [recognizedLLC,shares];grind
def ing (charitableDollars : Nat) := (beneficiary charitableDollars).portion
end TaxLaw.ReceiptsLaw
