import TaxLaw.ClassificationAtWork
namespace TaxLaw.DefinitionLaw
open Lean
inductive Labor where
 | abc (provedFreedomInContract provedFreedomInFact provedOutsideBusiness provedCustomarySameTrade : Bool)
 | borelloAfterExemptionOrCourt (employee : Option Bool)
 | specificRule (employee : Option Bool)
 | unsettledRule
 deriving Repr,DecidableEq,ToJson,FromJson
def translates : Labor → Conform.EmploymentRule
 | .abc a b c d => .abc (a&&b) c d
 | .borelloAfterExemptionOrCourt t | .specificRule t => .other t
 | .unsettledRule => .other none
structure Work where
 forPurpose : EmploymentUse
 worker : OnPayroll
 stateRule : Labor
 deriving Repr,ToJson,FromJson
def status (w : Work) :=
 Conform.laborTest ⟨w.worker.remuneration,translates w.stateRule,
                       includesAgent (w.forPurpose,w.worker),true⟩
/-- In the absence of any special provision overriding §17020.12(b)
    or §23045.6(b), the inclusion suffices for the enumerated use. -/
def OrdinaryLabor (w : Work) (v : Bool) :=
  w.stateRule=.borelloAfterExemptionOrCourt (some v) ∨ w.stateRule=.specificRule (some v) ∨
    (∃ a b c d, w.stateRule=.abc a b c d ∧ w.worker.remuneration ∧
         (v=false ↔ a=true ∧ b=true ∧ c=true ∧ d=true))
theorem inclusion_or_labor (w : Work) (v : Bool) :
 status w=some v ↔
   (IncludedAgent (w.forPurpose,w.worker) ∧ v=true) ∨
   (¬IncludedAgent (w.forPurpose,w.worker) ∧ OrdinaryLabor w v) := by
 rw [←(additional_employee_route _ _).mp rfl]
 cases h:includesAgent (w.forPurpose,w.worker)
 · cases s:w.stateRule <;>simp only [status,h,s,translates,Conform.laborTest,OrdinaryLabor] <;>grind
 · simp [status,h,Conform.laborTest,eq_comm]
def nonAgent : OnPayroll := {sellingPolicies with occupation:=.other}
def serves : Work := ⟨.accident106,sellingPolicies,.borelloAfterExemptionOrCourt (some false)⟩
theorem purpose_matters :
  status serves=some true ∧ status {serves with forPurpose:=.ordinary}=some false ∧
    status {serves with worker:={sellingPolicies with isolatedTransaction:=true}}=some false :=
 by decide +kernel
end TaxLaw.DefinitionLaw
