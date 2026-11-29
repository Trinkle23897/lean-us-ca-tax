import TaxLaw.NotificationAndRestoration
namespace TaxLaw.FiduciaryLaw
open Lean
/-- One resolved exemption otherwise subject to no further
    denials. California chapter 9 coverage and the §23732
    base are separate from the exemption inquiry. -/
structure PlanReceipts where
  record : Notices
  chapter9OtherwiseApplies : Bool
  unrelated23732 : Nat
  deriving Repr, ToJson, FromJson

def planDisposition (q : PlanReceipts) : Option (Bool × Option Nat) :=
  (denied503 true q.record).map fun denied =>
    let exempt := TaxExempt.qualified401 q.record.deal.qualifyingEntity && !denied
    (exempt,(onExemptTrust ⟨exempt,q.chapter9OtherwiseApplies,false,0,q.unrelated23732⟩).californiaRegular)

theorem exemption_survives_unrelated_tax (q : PlanReceipts) (v : Bool × Option Nat) :
    planDisposition q=some v ↔ dates503 true q.record ∧
     (v.1 ↔ TaxExempt.qualified401 q.record.deal.qualifyingEntity ∧ ¬StillDenied true q.record) ∧
     ((v.1 ∧ q.chapter9OtherwiseApplies) → v.2=some (TrustIncome.trustUBTI q.unrelated23732)) ∧
     ((¬v.1 ∨ ¬q.chapter9OtherwiseApplies) → v.2=none) := by
  have t := denied_until_restored true q.record true
  have f := denied_until_restored true q.record false
  cases v
  cases k : denied503 true q.record with
  | none => simp [planDisposition,k] at *;grind
  | some b => cases b <;> simp [planDisposition,k,onExemptTrust] at * <;> grind

def otherTax (year : Nat) : PlanReceipts := ⟨pensionNotice year,true,10000⟩
theorem no_forfeiture_by_ubit :
   planDisposition (otherTax 2023)=some (true,some 100) ∧
   planDisposition (otherTax 2024)=some (false,none) := by decide +kernel
end TaxLaw.FiduciaryLaw
