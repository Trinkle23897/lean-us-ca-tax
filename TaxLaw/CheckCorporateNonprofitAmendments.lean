import TaxLaw.CheckCorporateUnrelatedTariffs
import TaxLaw.ExemptInterestAndRent

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace Unrelated
open EntityIncomeLaw (ChurchLet protectedRent)

def trade := established "" (EntityIncomeLaw.activity_rule true)
  (EntityIncomeLaw.businessEvent (.poleRental true true))

structure Rent where
  protectedFromAllPart11Taxes : Nat
  leftToGeneralRules : Nat
  deriving Repr, DecidableEq, ToJson

def dividedRent (x : ChurchLet) : Rent :=
  ⟨protectedRent x,x.proceeds - protectedRent x⟩

theorem all_part_taxes (x : ChurchLet) (v : Rent) :
    some (dividedRent x) = some v ↔ v.protectedFromAllPart11Taxes + v.leftToGeneralRules = x.proceeds ∧
      (x.landlordExemptChurch ∧ x.exemptFunctionChurchProperty ∧ x.rentFromOtherExemptChurch →
        v.leftToGeneralRules = 0) ∧
      (¬(x.landlordExemptChurch ∧ x.exemptFunctionChurchProperty ∧ x.rentFromOtherExemptChurch) →
        v.protectedFromAllPart11Taxes = 0) := by
  have h := (EntityIncomeLaw.rent_exclusion x (protectedRent x)).mp rfl
  cases v
  simp [dividedRent]
  grind

def churchRent := established "" all_part_taxes ⟨true,true,true,true,12500⟩

structure Purchase where
  acquiredStamp : Nat
  pursuantToWrittenBindingContract : Bool
  inEffect19871013 : Bool
  remainedInEffectUntilPurchase : Bool
  deriving Repr, ToJson, FromJson

def amendedAllocation (x : Purchase) :=
  x.acquiredStamp > 19871013 &&
    !(x.pursuantToWrittenBindingContract && x.inEffect19871013 && x.remainedInEffectUntilPurchase)

def InPeriod (x : Purchase) :=
  19871014 ≤ x.acquiredStamp ∧
  (¬x.inEffect19871013 ∨ ¬x.remainedInEffectUntilPurchase ∨ ¬x.pursuantToWrittenBindingContract)

theorem binding_contract (x : Purchase) : amendedAllocation x ↔ InPeriod x := by
  simp [amendedAllocation, InPeriod]
  grind

structure Financing where
  propertyAcquiredByPartnership : Option Purchase
  partnershipInterestAcquired : Option Purchase
  financingBeforeStateExclusionCents : Nat
  participationInterest69980Cents : Nat
  deriving Repr, ToJson, FromJson

structure FinancingTreatment where
  generallyApply514 : Bool
  apply10214ToProperty : Bool
  apply10214ToPartnershipInterest : Bool
  debtRemainingFor514Cents : Nat
  deriving Repr, ToJson, DecidableEq

def financingTreatment (f : Financing) : Option FinancingTreatment :=
  if f.participationInterest69980Cents > f.financingBeforeStateExclusionCents then none
  else some ⟨true,f.propertyAcquiredByPartnership.any amendedAllocation,
    f.partnershipInterestAcquired.any amendedAllocation,
    f.financingBeforeStateExclusionCents - f.participationInterest69980Cents⟩

theorem component_and_dates (f : Financing) (v : FinancingTreatment) :
    financingTreatment f = some v ↔ v.generallyApply514 ∧
    (v.apply10214ToProperty ↔ ∃ q, f.propertyAcquiredByPartnership = some q ∧ InPeriod q) ∧
    (v.apply10214ToPartnershipInterest ↔ ∃ q, f.partnershipInterestAcquired = some q ∧ InPeriod q) ∧
    v.debtRemainingFor514Cents + f.participationInterest69980Cents = f.financingBeforeStateExclusionCents := by
  have dates (p : Option Purchase) : p.any amendedAllocation ↔ ∃ q, p = some q ∧ InPeriod q := by
    cases p <;> simp [binding_contract]
  cases v
  simp [financingTreatment,←dates]
  grind

def financed := established "教育法参与协议金额超过本笔总额" component_and_dates
  ⟨some ⟨19871014,true,true,true⟩,some ⟨19950630,false,false,false⟩,500,140⟩

inductive Government where
  | congress | californiaLegislature | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Lobbying where
  any501hElection : Bool
  affiliationsThroughBindingInstrumentsOnly : Nat
  affiliateBoardRepresentativesCanDirectOrBlockAction : Bool
  instrumentRequiresAlignmentOutsideCongress : Bool
  othersDirectlyOrIndirectlyBoundByThisOrganization : List (Government × Nat)
  deriving Repr, ToJson, FromJson

structure Attribution where
  applyFederal4911SubjectToCaliforniaChanges : Bool
  stateTaxUnder4911a1 : Nat
  aggregateAsOneOrganizationUnder4911f1 : Bool
  expensesAddedUnderSpecialGroupRule : Nat
  deriving Repr, ToJson, DecidableEq

def attributed (x : Lobbying) : Attribution :=
  let items := x.othersDirectlyOrIndirectlyBoundByThisOrganization
  let related := x.affiliationsThroughBindingInstrumentsOnly ≥ 2 &&
    !x.affiliateBoardRepresentativesCanDirectOrBlockAction && !x.instrumentRequiresAlignmentOutsideCongress
  let group := x.affiliationsThroughBindingInstrumentsOnly ≥ 2 || x.affiliateBoardRepresentativesCanDirectOrBlockAction
  ⟨true,0,x.any501hElection && group && !related,if x.any501hElection && related then
    ((items.filter (·.1 != .other)).map Prod.snd).sum else 0⟩

def stateAndCongress (p : Government × Nat) :=
  if p.1 ∈ [Government.californiaLegislature,.congress] then p.2 else 0

theorem federal_levy_omitted (x : Lobbying) (v : Attribution) :
    some (attributed x) = some v ↔ v.applyFederal4911SubjectToCaliforniaChanges ∧
      v.stateTaxUnder4911a1 = 0 ∧
      (v.aggregateAsOneOrganizationUnder4911f1 ↔ x.any501hElection ∧
        (x.affiliateBoardRepresentativesCanDirectOrBlockAction ∨
          (2 ≤ x.affiliationsThroughBindingInstrumentsOnly ∧ x.instrumentRequiresAlignmentOutsideCongress))) ∧
      v.expensesAddedUnderSpecialGroupRule =
        if x.affiliationsThroughBindingInstrumentsOnly ≤ 1 ∨ x.instrumentRequiresAlignmentOutsideCongress ∨
          x.affiliateBoardRepresentativesCanDirectOrBlockAction ∨ ¬x.any501hElection then 0
        else (x.othersDirectlyOrIndirectlyBoundByThisOrganization.map stateAndCongress).sum := by
  have e (ps : List (Government × Nat)) : ((ps.filter (·.1 != .other)).map Prod.snd).sum =
      (ps.map stateAndCongress).sum := by
    induction ps with
    | nil => rfl
    | cons p ps ih => cases k : p.1 <;> simp [k,stateAndCongress,ih]
  cases v
  simp [attributed,e]
  grind

def affiliates : Lobbying :=
  ⟨true,2,false,false,[(.congress,6000),(.other,1200),(.californiaLegislature,1700)]⟩

def legislativeActivity := established "" federal_levy_omitted affiliates

/-- RTC §23740(b) expands §4911(f)(4)(A), while the condition in the lead-in to (4) stays federal. -/
theorem group_gate_and_expense_scope :
    attributed affiliates = ⟨true,0,false,7700⟩ ∧
    attributed {affiliates with instrumentRequiresAlignmentOutsideCongress := true} = ⟨true,0,true,0⟩ := by
  decide +kernel

end Unrelated
end TaxLaw.CheckCorporate
