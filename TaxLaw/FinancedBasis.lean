import TaxLaw.TenantBondExamples
import TaxLaw.AffordableCredit
namespace TaxLaw.FinancingLaw
open Lean
-- §42(h)(4). Partition the verified aggregate basis, including
-- land, by obligation. Only obligations meeting (A) contribute;
-- the exemption from a *credit allocation* never substitutes for
-- §42(m) qualification, certification, underwriting or basis.
structure BondFinance where
 issueYear : Nat
 exempt103 : Bool
 takenIntoAccount146 : Bool
 timelyPrincipalRedemptionsOrRefunded146i6 : Bool
 aggregateFinanced : Nat
 includedEligibleBasisFinanced : Nat
 deriving Repr,ToJson,FromJson
structure Funded where
 firstTaxYearBeginningForService : Nat
 yearForSection42eRehab? : Option Nat
 basisBuildingAndLand : Nat
 eligibleBasis : Nat
 sources : List BondFinance
 deriving Repr,ToJson,FromJson
def exemptFinancing (s : BondFinance) :=
 s.exempt103 && s.takenIntoAccount146 && s.timelyPrincipalRedemptionsOrRefunded146i6
def exemptSources (x : Funded) := x.sources.filter exemptFinancing
def dollars (l : List BondFinance) := (l.map BondFinance.aggregateFinanced).sum
def eligiblePortion (l : List BondFinance) := (l.map BondFinance.includedEligibleBasisFinanced).sum
def total146 (x : Funded) := dollars (exemptSources x)
def new146 (x : Funded) := dollars ((exemptSources x).filter (fun j=>j.issueYear>2025))
def placedIntoService (x : Funded) := x.yearForSection42eRehab?.getD x.firstTaxYearBeginningForService
def tracedIssue (x : Funded) :=
 x.basisBuildingAndLand>0 && x.eligibleBasis≤x.basisBuildingAndLand &&
 (x.sources.all (fun u=>u.includedEligibleBasisFinanced≤u.aggregateFinanced)) &&
 dollars x.sources≤x.basisBuildingAndLand && eligiblePortion x.sources≤x.eligibleBasis &&
 dollars x.sources-eligiblePortion x.sources≤x.basisBuildingAndLand-x.eligibleBasis
def entireBuilding (updated : Bool) (x : Funded) : Bool :=
 2*total146 x≥x.basisBuildingAndLand ||
 (updated && placedIntoService x>2025 && 4*total146 x≥x.basisBuildingAndLand && 20*new146 x≥x.basisBuildingAndLand)
theorem quarter_and_one_twentieth (updated : Bool) (x : Funded) :
 entireBuilding updated x ↔
 100*total146 x≥50*x.basisBuildingAndLand ∨
 (updated ∧ placedIntoService x≥2026 ∧ 100*total146 x≥25*x.basisBuildingAndLand ∧
 100*new146 x≥5*x.basisBuildingAndLand) := by simp [entireBuilding];grind
def waiveAllocation (x : Funded) : Option (Bool × Nat) :=
 if !tracedIssue x then none else
 let all:=entireBuilding true x
 some (all,if all then x.eligibleBasis else eligiblePortion (exemptSources x))
theorem only_financed_basis (x : Funded) (v : Bool × Nat) :
 waiveAllocation x=some v ↔ tracedIssue x ∧ entireBuilding true x=v.1 ∧
 (v.1 → v.2=x.eligibleBasis) ∧ (¬v.1 → v.2=eligiblePortion (exemptSources x)) := by
 cases v; simp [waiveAllocation];grind
def fractionFinanced (recent : Nat) : Funded :=
 ⟨2026,none,1000000,900000,[⟨2025,true,true,true,250000-recent,250000-recent⟩,
                             ⟨2026,true,true,true,recent,recent⟩]⟩
def halfFinanced (n : Nat) : Funded :=
 ⟨2025,none,1200000,1000000,[⟨2025,true,true,true,n,500000⟩]⟩
-- The section-specific financing route is an alternative to a
-- federal allocation. Independent state reservation still required.
structure LocalProject where
 funding : Funded
 inCalifornia : Bool
 federalAllocationByCTCAC : Bool
 exclusivelyEligibleFarmworkerSetAside : Bool
 otherwiseQualifiesForFederal42h4B : Bool
 deriving Repr,ToJson,FromJson
def localAccess (updated : Bool) (x : LocalProject) : Option Bool :=
 if !tracedIssue x.funding then none else
 some (x.inCalifornia &&
    (x.federalAllocationByCTCAC || x.exclusivelyEligibleFarmworkerSetAside ||
     (x.otherwiseQualifiesForFederal42h4B && entireBuilding updated x.funding)))
theorem independent_state_route (updated : Bool) (x : LocalProject) (v : Bool) :
 localAccess updated x=some v ↔ tracedIssue x.funding ∧ (v ↔ x.inCalifornia ∧
 (x.federalAllocationByCTCAC ∨ x.exclusivelyEligibleFarmworkerSetAside ∨
   (x.otherwiseQualifiesForFederal42h4B ∧ entireBuilding updated x.funding))) := by
 simp [localAccess,ExclusionLaw.sameAnswer v];grind
def exampleRoute (afterChange : Bool) : LocalProject :=
 ⟨if afterChange then {fractionFinanced 50000 with firstTaxYearBeginningForService:=2027} else halfFinanced 600000,
 true,false,false,true⟩
end TaxLaw.FinancingLaw
