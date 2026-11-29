import TaxLaw.AbilityRights
namespace TaxLaw.ExclusionLaw
open Lean
-- Qualification is imposed on the State's program terms, not
-- merely on the size of a particular contribution.
structure DisabilityPlan where
 stateOrAgencyForEligibleQualifiedDisabilityExpenses : Bool
 requiresOneAccount : Bool
 enforcesCashAndAnnualLimits : Bool
 separatesAccounts : Bool
 maximumAnnualDirections : Nat
 forbidsLoanCollateral : Bool
 guardsStateProgramLimitIncludingPriorPrograms : Bool
 deriving Repr,ToJson,FromJson
def abilityProgram (ca : Bool) (x : DisabilityPlan) :=
 if x.stateOrAgencyForEligibleQualifiedDisabilityExpenses && x.requiresOneAccount &&
 x.enforcesCashAndAnnualLimits && x.separatesAccounts && x.maximumAnnualDirections≤2 &&
 x.forbidsLoanCollateral && x.guardsStateProgramLimitIncludingPriorPrograms
 then some (if ca then 23731 else 511) else none
theorem exempt_subject_to (ca : Bool) (x : DisabilityPlan) (v : Nat) :
 abilityProgram ca x=some v ↔
 ((ca=false ∧ v=511) ∨ (ca=true ∧ v=23731)) ∧
 x.requiresOneAccount ∧ x.maximumAnnualDirections<3 ∧ x.separatesAccounts ∧
 x.forbidsLoanCollateral ∧ x.guardsStateProgramLimitIncludingPriorPrograms ∧
 x.enforcesCashAndAnnualLimits ∧ x.stateOrAgencyForEligibleQualifiedDisabilityExpenses := by
 cases ca <;> simp [abilityProgram] <;> grind

-- Regular contributions for 2025 or 2026 only. California
-- examples use the operative CalABLE plan limits. Rollover
-- exemptions from the annual and aggregate limits differ.
inductive SourceABLE
 | ordinary | employeeExcess | rollover529Ac1C | from530Ad4B
 deriving Repr, ToJson, FromJson, DecidableEq
structure AbleCash where
 year : Nat
 source : SourceABLE
 amount : Nat
 cashPayment : Bool
 cumulativeRoomIncludingPriorPrograms : Nat
 baseUsedByAll : Nat
 extraAlreadyUsed : Nat
 beneficiaryContributingAsEmployeeIncluding401c : Bool
 noContributionsTo401a403a403bOr457bSpecifiedPlans : Bool
 adequateRecordsKept : Bool
 compensation219f1Included : Nat
 precedingPovertyLineForOne : Nat
 deriving Repr,ToJson,FromJson

def cashBase (x : AbleCash) := if x.year=2025 then 19000 else 20000
def worker (x : AbleCash) :=
 x.beneficiaryContributingAsEmployeeIncluding401c &&
 x.noContributionsTo401a403a403bOr457bSpecifiedPlans && x.adequateRecordsKept
def qualifiesCash (x : AbleCash) : Option Bool :=
 if x.year != 2025 && x.year != 2026 then none else
 let span:=x.amount≤x.cumulativeRoomIncludingPriorPrograms
 some (x.cashPayment && match x.source with
 | .ordinary => span && x.baseUsedByAll+x.amount≤cashBase x
 | .employeeExcess => span && worker x &&
     x.extraAlreadyUsed+x.amount≤min x.compensation219f1Included x.precedingPovertyLineForOne
 | .rollover529Ac1C => span
 | .from530Ad4B => x.year==2026)
def AllowedCash (x : AbleCash) : Prop :=
 x.cashPayment ∧ (x.source≠.from530Ad4B → x.amount≤x.cumulativeRoomIncludingPriorPrograms) ∧
 (x.source=.from530Ad4B → x.year=2026) ∧
 (x.source=.ordinary → x.amount+x.baseUsedByAll≤cashBase x) ∧
 (x.source=.employeeExcess → x.beneficiaryContributingAsEmployeeIncluding401c ∧
   x.noContributionsTo401a403a403bOr457bSpecifiedPlans ∧ x.adequateRecordsKept ∧
   x.extraAlreadyUsed+x.amount≤x.compensation219f1Included ∧
   x.extraAlreadyUsed+x.amount≤x.precedingPovertyLineForOne)
theorem contributed_by (x : AbleCash) (v : Bool) :
 qualifiesCash x=some v ↔ (x.year=2025 ∨ x.year=2026) ∧ (v=true ↔ AllowedCash x) := by
 have e (n a b : Nat) : n≤min a b ↔ n≤a ∧ n≤b := by omega
 cases s : x.source <;> simp [qualifiesCash,AllowedCash,worker,s,e,and_assoc,sameAnswer v] <;> grind
def extraContribution (no401k : Bool) : AbleCash :=
 ⟨2025,.employeeExcess,9800,true,20000,19000,0,true,no401k,true,9800,15060⟩
end TaxLaw.ExclusionLaw
