import TaxLaw.StateExclusionsByDate
import TaxLaw.FiscalTransition
import TaxLaw.FundingAndThrift
namespace TaxLaw.CompanyGroupLaw
open Lean
open SmallFirm (esop)
open RetirementLaw (FundingClause disregard)

structure CompensationPart where
   partOfSubchapterD : Nat
   displacedBySpecificRule : Bool
   versionForFederalTaxableYear : String
   versionSpecifiedBy23051_5 : String
   deriving Repr,ToJson,FromJson

def compensationVersion (x : CompensationPart) : Option String :=
    if x.displacedBySpecificRule then none else
    (SmallFirm.planReference x.partOfSubchapterD).map fun _ =>
     if x.partOfSubchapterD==2 then x.versionSpecifiedBy23051_5 else x.versionForFederalTaxableYear

theorem employer_rolling_conformity (x : CompensationPart) (v : Option String) :
    some (compensationVersion x)=some v ↔
       ((x.displacedBySpecificRule ∨ x.partOfSubchapterD∉[1,2,3]) ∧ v=none) ∨
       (¬x.displacedBySpecificRule ∧
         (((x.partOfSubchapterD=1 ∨ x.partOfSubchapterD=3) ∧ v=some x.versionForFederalTaxableYear) ∨
          (x.partOfSubchapterD=2 ∧ v=some x.versionSpecifiedBy23051_5))) := by
     simp [compensationVersion,SmallFirm.planReference];grind

/-- Eligibility with respect to this state limitation only.
    Applicable employee-plan deductions are measured separately. -/
structure EmployeeStock where
   year : Nat
   sCorporation : Bool
   cCorporation : Bool
   otherwiseEligible404a9 : Nat
   otherwiseEligible404k1 : Nat
   deriving Repr,ToJson,FromJson

def stateEmployeeStock (x : EmployeeStock) : Option (Bool × Nat × Nat) :=
   if x.sCorporation && x.cCorporation then none else
   let r := esop x.year x.sCorporation
   let recipient := x.cCorporation || x.sCorporation
   some (decide (1995≤x.year),if r.1 then x.otherwiseEligible404a9 else 0,
     if r.2 && recipient then x.otherwiseEligible404k1 else 0)

theorem year_and_corporate_class (x : EmployeeStock) (v : Bool × Nat × Nat) :
   stateEmployeeStock x=some v ↔ ¬(x.sCorporation ∧ x.cCorporation) ∧
     (v.1 ↔ 1995≤x.year) ∧
     v.2.1=(if x.sCorporation ∧ 1998≤x.year then 0 else x.otherwiseEligible404a9) ∧
     v.2.2=(if v.1 ∧ (x.cCorporation ∨ (x.sCorporation ∧ x.year<1998))
         then x.otherwiseEligible404k1 else 0) := by
   rcases v with ⟨a,b,c⟩
   simp [stateEmployeeStock,esop]
   rw [Bool.eq_iff_iff (b:=a)]
   simp;grind

theorem exempt_employer_funding (x : FundingClause) (v : Bool) :
    some (disregard x)=some v ↔
    (v ↔ x.federalSection=413 ∧
       ((x.subsection="b" ∧ x.paragraph=6) ∨ (x.subsection="c" ∧ x.paragraph=5))) :=
    RetirementLaw.only_two_clauses x v
end TaxLaw.CompanyGroupLaw
