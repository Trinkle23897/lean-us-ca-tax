import TaxLaw.AgencyPayrollCredit
namespace TaxLaw.DefinitionLaw
open Lean
inductive Event where
 | start | end | unchanged
 deriving DecidableEq,Repr,ToJson,FromJson
structure ReportFacts where
 applicableCurrentOrFormerAgency : Bool
 meets7705e2 : Bool
 event : Event
 informationNeededForCredit : Bool
 extraInformationForCreditOr3302Required : Bool
 deriving Repr,ToJson,FromJson
/-- Information to be specified in reporting / recordkeeping rules
    under §3511(g), with streamlining to the extent possible. -/
def reports (p : ReportFacts) :=
 (p.applicableCurrentOrFormerAgency && p.meets7705e2 && p.event != .unchanged,
  p.applicableCurrentOrFormerAgency && p.informationNeededForCredit,
  p.applicableCurrentOrFormerAgency && p.extraInformationForCreditOr3302Required)
theorem customer_ein_and_notice (p : ReportFacts) (v : Bool × Bool × Bool) :
 some (reports p)=some v ↔
 (v.1=true ↔ p.applicableCurrentOrFormerAgency ∧ p.meets7705e2 ∧ (p.event=.start ∨ p.event=.end)) ∧
 (v.2.1=true ↔ p.applicableCurrentOrFormerAgency ∧ p.informationNeededForCredit) ∧
 (v.2.2=true ↔ p.applicableCurrentOrFormerAgency ∧ p.extraInformationForCreditOr3302Required) := by
 obtain ⟨a,b,c⟩:=v; cases k:p.event <;> simp [reports,k] <;>grind

inductive Authority where
 | outsideGrant | mayPrescribe | shallPrescribe
 deriving Repr,ToJson,DecidableEq
def implementRules (necessaryOrAppropriateToCarryOutSection : Bool) :=
 if necessaryOrAppropriateToCarryOutSection then Authority.shallPrescribe else .outsideGrant
theorem authority_to_implement (x : Bool) (v : Authority) :
 some (implementRules x)=some v ↔ (x=true ∧ v=.shallPrescribe ∨ x=false ∧ v=.outsideGrant) := by
 cases x <;>simp [implementRules,eq_comm]

def premiumRules (moreFrequent_and_solelyForCollection : Bool × Bool) :=
 if moreFrequent_and_solelyForCollection.1 && moreFrequent_and_solelyForCollection.2
 then Authority.mayPrescribe else .outsideGrant
theorem expense_from_collecting_only (x : Bool × Bool) (v : Authority) :
 some (premiumRules x)=some v ↔
   ((x.1 ∧ x.2 ∧ v=.mayPrescribe) ∨ ((¬x.1 ∨ ¬x.2) ∧ v=.outsideGrant)) := by
 unfold premiumRules;grind
end TaxLaw.DefinitionLaw
