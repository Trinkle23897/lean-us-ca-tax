import TaxLaw.WhichBasisCarries
namespace TaxLaw.DefinitionLaw
open Lean
/-- Pledges financed directly or indirectly by the covered property
    cannot be counted toward the lessor's at-risk interest. -/
structure Secured where
 netFMV : Nat
 coveredAsset : Bool
 financedWithDebtSecuredByCoveredAsset : Bool
 deriving Repr,ToJson,FromJson
def counts (r : Secured) :=
 !r.coveredAsset && !r.financedWithDebtSecuredByCoveredAsset
def pledged (xs : List Secured) :=
 (xs.map (fun r => if counts r then r.netFMV else 0)).sum
theorem only_outside_property (xs : List Secured) :
    pledged xs=((xs.filter counts).map Secured.netFMV).sum := by
  unfold pledged;induction xs with
  | nil => simp
  | cons a xs ih => cases k:counts a <;>simp [k,ih]
inductive Terminal where
 | adjustedByDispositionProceeds
 | dealer (predeterminedRepurchaseAndResaleRequired substantiallyEquivalent : Bool)
 | none
 deriving Repr,DecidableEq,ToJson,FromJson
def clause : Terminal → Bool
 | .adjustedByDispositionProceeds => true
 | .dealer r e => r && e
 | .none => false
structure Agreement where
 vehicleOrTrailer : Bool
 personalLiability : Nat
 pledgesSoSecured : List Secured
 acquisitionDebt : Nat
 intendedBusinessUse : Nat
 totalUse : Nat
 separateWrittenSignedCertificationUnderPerjury : Bool
 statementLegiblyReportsFederalOwnerNotice : Bool
 lessorKnowsFalse : Bool
 adjustment : Terminal
 leaseIgnoringClause : Bool
 deriving Repr,ToJson,FromJson
def withAgreement (x : Agreement) : Conform.Motor :=
 ⟨x.vehicleOrTrailer,x.personalLiability,pledged x.pledgesSoSecured,x.acquisitionDebt,
   if 2*x.intendedBusinessUse>x.totalUse then 5001 else 5000,
   x.separateWrittenSignedCertificationUnderPerjury,x.statementLegiblyReportsFederalOwnerNotice,
   x.lessorKnowsFalse,clause x.adjustment,x.leaseIgnoringClause⟩
/-- A negative field means that this provision alone does not grant
    the indicated treatment. It supplies no contrary rule. -/
structure VehicleTerms where
 mustTreatAsLease : Bool
 lesseeCannotOwnDuringTerm : Bool
 deriving Repr,DecidableEq,ToJson
def renting (x : Agreement) : Option VehicleTerms :=
 if x.totalUse=0 ∨ x.intendedBusinessUse>x.totalUse then none else
   let q:=Conform.coveredMotor (withAgreement x)
   some ⟨q&&x.leaseIgnoringClause,q⟩
def TerminalAgreement (x : Agreement) :=
 x.vehicleOrTrailer ∧ x.personalLiability + ((x.pledgesSoSecured.filter counts).map Secured.netFMV).sum≥x.acquisitionDebt ∧
 2*x.intendedBusinessUse>x.totalUse ∧ x.separateWrittenSignedCertificationUnderPerjury ∧
 x.statementLegiblyReportsFederalOwnerNotice ∧ ¬x.lessorKnowsFalse ∧
    (x.adjustment=.adjustedByDispositionProceeds ∨ x.adjustment=.dealer true true)
theorem lessee_and_property (x : Agreement) (v : VehicleTerms) :
 renting x=some v ↔ x.totalUse>0 ∧ x.intendedBusinessUse≤x.totalUse ∧
   (v.lesseeCannotOwnDuringTerm=true ↔ TerminalAgreement x) ∧
   (v.mustTreatAsLease=true ↔ v.lesseeCannotOwnDuringTerm ∧ x.leaseIgnoringClause) := by
 have term : Conform.coveredMotor (withAgreement x)=true ↔ TerminalAgreement x := by
    cases a:x.adjustment <;>simp [Conform.coveredMotor,withAgreement,TerminalAgreement,a,clause,only_outside_property] <;>grind
 cases v;unfold renting;grind
def leaseEx : Agreement :=
  ⟨true,11000,[⟨10000,true,false⟩,⟨9000,false,false⟩],20000,10001,20000,true,true,false,.dealer true true,true⟩
end TaxLaw.DefinitionLaw
