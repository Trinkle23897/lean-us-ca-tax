import TaxLaw.ServiceOrLease
namespace TaxLaw.DefinitionLaw
open Lean
/-- §3121(d). Ordinary status and the four statutory occupations
    require their legal classification including applicable regulations.
    The contribution wage base and employment exceptions are separate. -/
inductive Occupation where
 | driverOfEnumeratedDeliveries
 | fullTimeLifeSales
 | homeWorkerOnSuppliedGoodsToSpecificationAndReturn
 | fullTimeTravelingOrCitySalesOfQualifiedOrders
 | other
 deriving Repr,DecidableEq,ToJson,FromJson
structure OnPayroll where
 officerWithinRule : Bool
 commonLaw : Bool
 includedUnder218Or218A : Bool
 occupation : Occupation
 remuneration : Bool
 contractExpectsSubstantiallyAllPersonally : Bool
 substantialInvestmentExceptTransport : Bool
 isolatedTransaction : Bool
 deriving Repr,ToJson,FromJson
def fica (p : OnPayroll) :=
 p.officerWithinRule || p.commonLaw || p.includedUnder218Or218A ||
 (p.remuneration && p.occupation != .other && p.contractExpectsSubstantiallyAllPersonally &&
 !p.substantialInvestmentExceptTransport && !p.isolatedTransaction)
def EmployeeD (p : OnPayroll) :=
 p.officerWithinRule ∨ p.commonLaw ∨ p.includedUnder218Or218A ∨
 (¬p.officerWithinRule ∧ ¬p.commonLaw ∧ p.occupation≠.other ∧ p.remuneration ∧
    p.contractExpectsSubstantiallyAllPersonally ∧ ¬p.substantialInvestmentExceptTransport ∧ ¬p.isolatedTransaction)
theorem additional_workers (p : OnPayroll) (v : Bool) :
 some (fica p)=some v ↔ (v=true ↔ EmployeeD p) := by
 rw [Option.some.injEq,Bool.eq_iff_iff]
 simp [fica,EmployeeD];grind

inductive EmploymentUse where
 | groupTerm79 | accident104 | accident105 | accident106 | planContributions
 | planOrTrustDistributions | cafeteria125 | ordinary
 deriving Repr,ToJson,FromJson,DecidableEq
def includesAgent (p : EmploymentUse × OnPayroll) :=
  p.1 != .ordinary && p.2.occupation==.fullTimeLifeSales && fica p.2
def IncludedAgent (p : EmploymentUse × OnPayroll) :=
  p.2.occupation=.fullTimeLifeSales ∧ EmployeeD p.2 ∧ p.1≠.ordinary
theorem additional_employee_route (p : EmploymentUse × OnPayroll) (v : Bool) :
 some (includesAgent p)=some v ↔ (v=true ↔ IncludedAgent p) := by
 rw [Option.some.injEq,Bool.eq_iff_iff]
 have i:=(additional_workers p.2 _).mp rfl
 simp [includesAgent,IncludedAgent]; grind
def sellingPolicies : OnPayroll :=
 ⟨false,false,false,.fullTimeLifeSales,true,true,false,false⟩
end TaxLaw.DefinitionLaw
