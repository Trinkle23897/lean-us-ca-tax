import TaxLaw.ExemptMemberCategories
namespace TaxLaw.EntityIncomeLaw
open Lean
/-- Additional state, county and municipal levies imposed directly on
    the institution. Part 11 recognition is considered separately. -/
inductive OtherLevy where
  | realProperty | utilityUse | salesOrUse | energySurcharge | emergencyTelephone
  | unrelatedIncome | vehicleRegistration | vehicleOperation | residual
  deriving Lean.FromJson, Lean.ToJson, Repr, DecidableEq

structure FinanceLevy where
  meetsGov57600OrFin14002 : Bool
  imposedOnInstitution : Bool
  levy : OtherLevy
  deriving Lean.FromJson, Lean.ToJson, Repr

def retainedByUnion (a : OtherLevy) :=
   [OtherLevy.realProperty,.utilityUse,.salesOrUse,.energySurcharge,.emergencyTelephone,
       .unrelatedIncome,.vehicleRegistration,.vehicleOperation].contains a

def financialExemption (bank : Bool) (x : FinanceLevy) :=
   x.meetsGov57600OrFin14002 && x.imposedOnInstitution &&
      (bank || x.levy == .residual)

theorem finance_levy_rule (bank : Bool) (x : FinanceLevy) (v : Bool) :
   some (financialExemption bank x)=some v ↔
      (v ↔ x.meetsGov57600OrFin14002 ∧ x.imposedOnInstitution ∧
         (¬bank → ¬retainedByUnion x.levy)) := by
   have h : retainedByUnion x.levy ↔ x.levy ≠ .residual := by
      cases x.levy <;> decide
   simp [financialExemption,h]; grind

inductive Vehicle where
  | corporation | trust | partnershipLLC | disregardedLLC | corporateLLC | other
  deriving Lean.FromJson, Lean.ToJson, Repr, DecidableEq

structure TitleHolder where
   vehicle : Vehicle
   termsOfParagraphApartFromForm : Bool
   recognizedUnderThisSection : Bool
   deriving Lean.FromJson, Lean.ToJson, Repr

def isCompany (v : Vehicle) :=
   v == .partnershipLLC || v == .disregardedLLC || v == .corporateLLC

def holderForm (many : Bool) (x : TitleHolder) :=
   x.vehicle == .corporation || (many && x.vehicle == .trust) || isCompany x.vehicle

structure HolderStatus where
   meetsCategory : Bool
   exemptUnderPart11 : Bool
   chapter10_6TaxAndFeesExempt : Bool
   deriving Lean.ToJson, Repr, DecidableEq

def titleRelief (many : Bool) (x : TitleHolder) : HolderStatus :=
   let member := x.termsOfParagraphApartFromForm && holderForm many x
   let exempt := member && x.recognizedUnderThisSection
   ⟨member,exempt,exempt && isCompany x.vehicle⟩

theorem holder_and_llc_tax (many : Bool) (x : TitleHolder) (a : HolderStatus) :
   some (titleRelief many x)=some a ↔
      (a.meetsCategory ↔ x.termsOfParagraphApartFromForm ∧
         (x.vehicle = .corporation ∨ (many ∧ x.vehicle = .trust) ∨ isCompany x.vehicle)) ∧
      (a.exemptUnderPart11 ↔ a.meetsCategory ∧ x.recognizedUnderThisSection) ∧
      (a.chapter10_6TaxAndFeesExempt ↔ a.exemptUnderPart11 ∧
          (x.vehicle = .corporateLLC ∨ x.vehicle = .partnershipLLC ∨ x.vehicle = .disregardedLLC)) := by
   cases a; simp [titleRelief,holderForm,isCompany]; grind

structure DomesticSociety where
   createdOrOrganizedInUS : Bool
   underUSStateOrTerritoryLaw : Bool
   fraternalLodgeSystem : Bool
   exclusivelyPermittedEarnings : Bool
   benefitPlan : Bool
   deriving Lean.FromJson, Lean.ToJson, Repr

def domesticMember (x : DomesticSociety) :=
   TaxExempt.satisfies true (.domesticLodge ((x.createdOrOrganizedInUS || x.underUSStateOrTerritoryLaw) &&
         x.fraternalLodgeSystem && x.exclusivelyPermittedEarnings) x.benefitPlan)

theorem domestic_lodge_rule (x : DomesticSociety) (v : Bool) :
   some (domesticMember x)=some v ↔
    (v ↔ (x.createdOrOrganizedInUS ∨ x.underUSStateOrTerritoryLaw) ∧
       x.fraternalLodgeSystem ∧ x.exclusivelyPermittedEarnings ∧ ¬x.benefitPlan) := by
   simp [domesticMember,TaxExempt.satisfies];grind

inductive LaborPurpose where
   | labor | horticulture | cultivate | crops | aquatic | livestock | otherAgricultural | neither
   deriving Lean.ToJson, Lean.FromJson, Repr, DecidableEq

structure Cooperative where
   yearBegan : Nat
   purpose : LaborPurpose
   ca24404 : Bool
   ca24405 : Bool
   determined501c5 : Bool
   deriving Lean.FromJson, Lean.ToJson, Repr

def agriculturalStatus (q : Cooperative) : Option Bool :=
   if q.yearBegan < 1983 then none else
      some (q.purpose != .neither && TaxExempt.satisfies true
          (.agriculturalLaborHorticulture (q.ca24404 || q.ca24405) q.determined501c5))

theorem labor_exception (q : Cooperative) (v : Bool) :
   agriculturalStatus q = some v ↔ q.yearBegan ≥ 1983 ∧
       (v ↔ q.purpose ≠ .neither ∧ ((q.ca24404 ∨ q.ca24405) → q.determined501c5)) := by
   simp [agriculturalStatus,TaxExempt.satisfies];grind
end TaxLaw.EntityIncomeLaw
