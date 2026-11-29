import TaxLaw.TimeOfDeferralElection
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)

/-- §409A(b)(1) also reaches a domestic asset held in an
    offshore arrangement. The service-location exception looks
    specifically to the jurisdiction where the *assets* are. -/
structure Reserve where
  heldUnderSpecifiedArrangementForDeferredCompensation : Bool
  dateSetAside : Date
  assetsOrArrangementInitiallyAbroad : Bool
  transferAbroad : Option Date
  assetsInForeignJurisdictionOfSubstantiallyAllServices : Bool
  regulatoryExemption : Bool
  deriving Repr, ToJson, FromJson

def abroadDates (p : Reserve) :=
  p.dateSetAside.valid && p.transferAbroad.all (fun d => d.valid && p.dateSetAside.stamp ≤ d.stamp)

inductive Property where
  | outsideClause | deemedOn (date : Date)
  deriving DecidableEq, Repr, ToJson

def reservedAbroad (p : Reserve) : Option Property :=
  if !abroadDates p then none
  else if !p.heldUnderSpecifiedArrangementForDeferredCompensation ||
          p.assetsInForeignJurisdictionOfSubstantiallyAllServices || p.regulatoryExemption then some .outsideClause
  else if p.assetsOrArrangementInitiallyAbroad then some (.deemedOn p.dateSetAside)
  else some ((p.transferAbroad.map Property.deemedOn).getD .outsideClause)

def Offshore (p : Reserve) (d : Date) :=
  p.heldUnderSpecifiedArrangementForDeferredCompensation ∧ ¬p.assetsInForeignJurisdictionOfSubstantiallyAllServices ∧
  ¬p.regulatoryExemption ∧
    ((p.assetsOrArrangementInitiallyAbroad ∧ d=p.dateSetAside) ∨
     (¬p.assetsOrArrangementInitiallyAbroad ∧ p.transferAbroad=some d))

def AbroadTreatment (p : Reserve) : Property → Prop
  | .deemedOn d => Offshore p d
  | .outsideClause =>
      ¬p.heldUnderSpecifiedArrangementForDeferredCompensation ∨ p.regulatoryExemption ∨
      p.assetsInForeignJurisdictionOfSubstantiallyAllServices ∨
      (¬p.assetsOrArrangementInitiallyAbroad ∧ p.transferAbroad = none)

theorem at_first_foreign_location (p : Reserve) (v : Property) :
    reservedAbroad p = some v ↔ abroadDates p ∧ AbroadTreatment p v := by
  cases v <;> cases t : p.transferAbroad <;> simp [reservedAbroad,AbroadTreatment,Offshore,t] <;> grind

structure FinancialRestriction where
  planFirstProvidedFinancialHealthTrigger : Option Date
  assetsFirstRestrictedDueToHealth : Option Date
  regulatoryExemption : Bool
  deriving Repr, ToJson, FromJson

def earliest (p : FinancialRestriction) :=
  match p.planFirstProvidedFinancialHealthTrigger, p.assetsFirstRestrictedDueToHealth with
  | some a,some b => some (if b.stamp < a.stamp then b else a)
  | none,b => b
  | a,none => a

def linkedToHealth (p : FinancialRestriction) : Option Property :=
  if p.planFirstProvidedFinancialHealthTrigger.all Date.valid && p.assetsFirstRestrictedDueToHealth.all Date.valid
  then some (if p.regulatoryExemption then .outsideClause else ((earliest p).map Property.deemedOn).getD .outsideClause)
  else none

theorem first_provision_or_restriction (p : FinancialRestriction) (v : Property) :
    linkedToHealth p = some v ↔
    p.planFirstProvidedFinancialHealthTrigger.all Date.valid ∧ p.assetsFirstRestrictedDueToHealth.all Date.valid ∧
      (v = .outsideClause ↔ p.regulatoryExemption ∨
        (p.planFirstProvidedFinancialHealthTrigger=none ∧ p.assetsFirstRestrictedDueToHealth=none)) ∧
      (∀ d, v = .deemedOn d →
        (p.planFirstProvidedFinancialHealthTrigger=some d ∧
         p.assetsFirstRestrictedDueToHealth.all (fun b => d.stamp ≤ b.stamp)) ∨
        (p.assetsFirstRestrictedDueToHealth=some d ∧
         p.planFirstProvidedFinancialHealthTrigger.all (fun a => d.stamp < a.stamp))) := by
  cases h : p.planFirstProvidedFinancialHealthTrigger <;> cases k : p.assetsFirstRestrictedDueToHealth <;>
    cases v <;> simp [linkedToHealth,earliest,h,k] <;> grind

def reserveFor (same : Bool) : Reserve :=
  ⟨true,⟨2024,1,1⟩,false,some ⟨2025,2,2⟩,same,false⟩
end TaxLaw.RetirementLaw
