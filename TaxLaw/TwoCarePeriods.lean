import TaxLaw.AllocatingTheCareLimit
namespace TaxLaw.DefinitionLaw
open Lean
/-- Equal payment rate method. The two other holders receive
    payments only in the second period. Both periods together
    cover the entire 365-day year. Limits do not carry forward. -/
structure ThreePayees where
  need : Need
  policyConditionsCommonToAll : Covered
  first : Window
  second : Window
  periodAgreementAndAllFactsOnPost1996StandaloneContractsVerified : Bool
  deriving Repr,ToJson,FromJson
def splitYear (x : ThreePayees) :=
  x.periodAgreementAndAllFactsOnPost1996StandaloneContractsVerified && (course x.need).2 &&
   filterPlan x.policyConditionsCommonToAll && x.first.days+x.second.days==365 &&
    x.first.periodicSecond+x.first.periodicThird==0
    && x.first.terminal101g+x.second.terminal101g==0
def twoStatements (x : ThreePayees) : Option (SplitLimit × SplitLimit) := do
 if !splitYear x then none else
  let first ← allocateCare x.first
  let second ← allocateCare x.second
  return (first,second)
def FullYear (x : ThreePayees) (v : SplitLimit × SplitLimit) :=
 splitYear x ∧ Certified x.need ∧ ApprovedCare x.policyConditionsCommonToAll ∧
    SplitCorrect x.first v.1 ∧ SplitCorrect x.second v.2
theorem separate_statements (x : ThreePayees) (v : SplitLimit × SplitLimit) :
 twoStatements x=some v ↔ FullYear x v := by
 have courseOk:=(certified_and_prescribed x.need _).mp rfl
 have terms:=(qualified_terms x.policyConditionsCommonToAll _).mp rfl
 have valid (h : splitYear x) : Certified x.need ∧ ApprovedCare x.policyConditionsCommonToAll := by
   simp only [splitYear,Bool.and_eq_true] at h;grind
 cases v
 simp only [FullYear,←all_returns_accounted_for]
 cases h:splitYear x <;> simp [twoStatements,h,Option.bind_eq_some_iff];grind

/-- IRS 2025 Form 8853, example 2. Synthetic eligibility details
    with the published day, cost, reimbursement and per diem inputs. -/
def formExample (second : Nat) : ThreePayees :=
 ⟨needsTwo .dressing,regularCare,⟨181,27150,13575,12000,0,0,0,true⟩,
    ⟨184,27600,13800,12000,second,18000,0,true⟩,true⟩
def lines25and26 (x : SplitLimit × SplitLimit) :=
 (x.1.line25Insured+x.2.line25Insured,x.2.line25Second,x.2.line25Third,
  x.1.line26Insured+x.2.line26Insured,x.2.line26Second,x.2.line26Third)
set_option maxRecDepth 10000 in
theorem irs_example_two :
    (twoStatements (formExample 33000)).map lines25and26=some (74445,33311,18169,0,0,0) :=
 by decide +kernel
end TaxLaw.DefinitionLaw
