import TaxLaw.BargainingAndMembership
import TaxLaw.PartEntities
namespace TaxLaw.DefinitionLaw
open Lean
/-- Single- and multifamily dwellings, dedicated public or
    nonprofit resident facilities and nontransient mobile homes
    are sufficient categories in (v), without foreclosing others. -/
inductive RealSecurity where
 | residentialOrPrimarilyChurchNowOrFromProceedsOrImprovements
 | mixedMultifamily (residential planned : Nat)
 | landAcquisitionOrDevelopment (regulatoryAssurance becameResidentialWithinThreeFromAcquisition : Bool)
 | qualifiedUrbanRenewalOrAssistanceAreaIncludingImprovement
 | educationalHealthOrWelfareFacility
 deriving Repr,DecidableEq,ToJson,FromJson
def deemEntire : RealSecurity → Option Bool
 | .mixedMultifamily a b => if b=0 ∨ b<a then none else some (decide (5*a>4*b))
 | .landAcquisitionOrDevelopment a b =>
    some (Conform.earnedResidentialTreatment 0 a b).2
 | _ => some true
def validLoan : RealSecurity → Prop
 | .mixedMultifamily a b => b>0 ∧ a≤b
 | _ => True
def EntireLoan : RealSecurity → Prop
 | .mixedMultifamily a b => 100*a>80*b
 | .landAcquisitionOrDevelopment a b => a ∧ b
 | _ => True
theorem plan_and_actual_use (p : RealSecurity) (v : Bool) :
 deemEntire p=some v ↔ validLoan p ∧ (v=true ↔ EntireLoan p) := by
 cases p <;> simp [deemEntire,validLoan,EntireLoan,Conform.earnedResidentialTreatment] <;> grind

/-- From clauses (i) through (x). Split any mixed loan without
    deemed coverage only after separately establishing the eligible
    amount. A negative deemed answer alone does not value that share. -/
inductive LoanAsset where
 | cash
 | publicObligationOrInstrumentalitySecurity (interestExcluded103 : Bool)
 | authorizedStateMemberDepositInsurerCertificateOrObligation
 | securedByMemberDepositOrShare
 | qualifiedLoansVthroughVII
 | propertyFromDefaultAndLiquidationOfVthroughVII
 | qualifyingEducationOrVocationalRegulatedLoan
 | associationPropertyUsedInSavingsLoanBusiness
 | other
 deriving Repr,DecidableEq,ToJson,FromJson
def direct : LoanAsset → Bool
 | .publicObligationOrInstrumentalitySecurity true | .other => false
 | _ => true
theorem enumerated_asset (a : LoanAsset) :
 direct a=true ↔ a≠.other ∧ a≠.publicObligationOrInstrumentalitySecurity true := by
 cases a <;>simp [direct]; grind
/-- Valid nonzero scale. Values are fractions in a **common**
    unit, so applying the strict and weak thresholds needs no rounding. -/
abbrev Weighted := Nat × Nat
def at95 (eligible whole : Nat) :=
 if 20*eligible ≥ 19*whole then whole else eligible
def lookThrough (p : Weighted) : Option Weighted :=
  if p.2=0 ∨ p.1>p.2 then none else some (at95 p.1 p.2,p.2)
theorem whole_or_fraction (p : Weighted) (v : Weighted) :
 lookThrough p=some v ↔ 0<p.2 ∧ p.1≤p.2 ∧ v.2=p.2 ∧
  ((100*p.1≥95*p.2 ∧ v.1=v.2) ∨ (100*p.1<95*p.2 ∧ v.1=p.1)) := by
 cases v; unfold lookThrough at95; grind
end TaxLaw.DefinitionLaw
