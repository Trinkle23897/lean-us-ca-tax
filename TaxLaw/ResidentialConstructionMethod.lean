import TaxLaw.ReceiptsAndAccounting
namespace TaxLaw.AnnualTaxLaw
open Lean
/-- Absence of mandatory percentage-of-completion treatment in this
    calculation leaves other reporting requirements in place. -/
def constructionMethod (before70430 : Bool) (x : Alt.Contract) :=
  if Alt.validContract x then some (if before70430 then Accounts.inState x else Alt.requiredMethod x) else none

def ContractOutcome (before70430 : Bool) (x : Alt.Contract) (v : Alt.Selected) :=
  let later := !before70430 && x.firstDayOfTaxYear.stamp>20250704
  let home := 4*x.estimatedTotal≤5*x.costAtMostFourUnitHomes
  let housing := 4*x.estimatedTotal≤5*x.costAllResidential
  let exempt := if later then housing else home
  let small := ¬x.prohibitedShelter ∧ x.receipts448c ∧ x.estimatedMonths≤24
  (v.longTerm=true ↔ ¬x.completedInEntryYear) ∧
  v.expandedResidentialException=later ∧
  (v.residentialOutsideMandatoryPCM=true ↔ v.longTerm ∧ exempt) ∧
  (v.article56RequiresPCM=true ↔ v.longTerm ∧ ¬exempt) ∧
  (v.simplifiedAllocationForAMT=true ↔ v.article56RequiresPCM ∧ small) ∧
  (v.regularMinimumPCMpercent=if ¬v.article56RequiresPCM ∨ small then 0 else if housing then 70 else 100) ∧
  (v.mandatory263AUnder460e1=true ↔ v.residentialOutsideMandatoryPCM ∧
      (¬x.receipts448c ∨ (if later ∧ ¬home then 36 else 24)<x.estimatedMonths))

theorem commencement_and_eighty_percent (early : Bool) (x : Alt.Contract) (v : Alt.Selected) :
    constructionMethod early x=some v ↔ Alt.validContract x ∧ ContractOutcome early x v := by
  unfold constructionMethod ContractOutcome
  rcases v with ⟨l,t,h,n,a,s,b⟩
  cases early <;>
    simp [Accounts.inState,Alt.requiredMethod,Alt.mustCapitalize,Alt.isExcepted,Alt.smallContract,
          Alt.expanded,Alt.residential,Alt.homeContract] <;> grind

theorem contract_unchanged_for_calendar_year (p : Alt.Contract)
    (starts : p.firstDayOfTaxYear.stamp≤20250704) :
    constructionMethod true p = constructionMethod false p := by
  have same : Alt.expanded p=false := by simp [Alt.expanded];omega
  simp [constructionMethod,Accounts.inState,Alt.requiredMethod,Alt.mustCapitalize,Alt.isExcepted,same,
    Bool.and_assoc]

/-- §460(f)(1) and (2) classify manufacture, not just construction. -/
structure Project where
  unfinishedInEntryYear : Bool
  buildingInstallationOrConstruction : Bool
  manufacture : Bool
  uniqueOutsideNormalFinishedInventory : Bool
  normalMonthsToComplete : Nat
  deriving Repr,ToJson,FromJson

def longManufacture (x : Project) :=
  x.unfinishedInEntryYear && (x.buildingInstallationOrConstruction ||
    (x.manufacture && (x.uniqueOutsideNormalFinishedInventory || x.normalMonthsToComplete>12)))

theorem exceptional_manufacture (x : Project) (r : Bool) :
    some (longManufacture x)=some r ↔ (r=true ↔ x.unfinishedInEntryYear ∧
      (x.buildingInstallationOrConstruction ∨
      (x.manufacture ∧ (12<x.normalMonthsToComplete ∨ x.uniqueOutsideNormalFinishedInventory)))) := by
  cases r <;> simp [longManufacture] <;> grind

structure BondedCompany where
  chapter2 : Bool
  performanceInState : Bool
  requiresMoreThanYear : Bool
  sufficientBondOrSecurity : Bool
  deriving Repr,ToJson,FromJson

def mayMandate (x : BondedCompany) :=
  x.chapter2 && x.performanceInState && x.requiresMoreThanYear && !x.sufficientBondOrSecurity

theorem separate_power_of_board (x : BondedCompany) (v : Bool) :
    some (mayMandate x)=some v ↔
     Rules.Clauses (x.chapter2 ∧ x.performanceInState ∧ x.requiresMoreThanYear)
        x.sufficientBondOrSecurity false true false v := by
  cases v <;> simp [mayMandate,Rules.Clauses] <;> grind
end TaxLaw.AnnualTaxLaw
