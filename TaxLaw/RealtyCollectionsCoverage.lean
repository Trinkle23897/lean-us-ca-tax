import TaxLaw.RealtyCollectionsRules
namespace TaxLaw.RealtyCollectionsLaw
open Lean
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def securedDuesCode : DueQuestion → Code
  | .ordinaryNovember .. => .ordinaryNovember
  | .ordinaryFebruary .. => .ordinaryFebruary
  | .ordinarySequence .. => .ordinarySequence
  | .earlyDiscount .. => .earlyDiscount
  | .advanceDate .. => .advanceDate
  | .countyElection .. => .countyElection
  | .securedLandCharge .. => .securedLandCharge
  | .chosenNovember .. => .chosenNovember
  | .chosenFebruary .. => .chosenFebruary
  | .chosenSequence .. => .chosenSequence

theorem securedDues_every_paragraph (x : DueQuestion) :
    coveredRows (duesPlan x) (securedDuesCode x).words ∧
    consequence ⟨securedDuesCode x,some true,.securedDues x⟩ = .effect (.securedDues (decidePlan (duesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def propertyDelinquencyCode : DelinquencyQuestion → Code
  | .noticePeriod .. => .noticePeriod
  | .securedDecember .. => .securedDecember
  | .securedApril .. => .securedApril
  | .shiftedDay .. => .shiftedDay
  | .ordinaryCost .. => .ordinaryCost
  | .ordinaryPartial .. => .ordinaryPartial
  | .electedDecember .. => .electedDecember
  | .electedApril .. => .electedApril
  | .electedDay .. => .electedDay
  | .electedCost .. => .electedCost
  | .electedPartial .. => .electedPartial

theorem propertyDelinquency_every_paragraph (x : DelinquencyQuestion) :
    coveredRows (delinquencyPlan x) (propertyDelinquencyCode x).words ∧
    consequence ⟨propertyDelinquencyCode x,some true,.propertyDelinquency x⟩ = .effect (.propertyDelinquency (decidePlan (delinquencyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def levyAllocationCode : LevyQuestion → Code
  | .deductTaxes .. => .deductTaxes
  | .disallowTaxes .. => .disallowTaxes
  | .statePropertyTaxes .. => .statePropertyTaxes

theorem levyAllocation_every_paragraph (x : LevyQuestion) :
    coveredRows (levyPlan x) (levyAllocationCode x).words ∧
    consequence ⟨levyAllocationCode x,some true,.levyAllocation x⟩ = .effect (.levyAllocation (decidePlan (levyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ordinaryNovember => interpretationOf library securedDuesCode duesPlan
      .securedDues .securedDues securedDues_every_paragraph (.ordinaryNovember (principalExample false))
  | .ordinaryFebruary => interpretationOf library securedDuesCode duesPlan
      .securedDues .securedDues securedDues_every_paragraph (.ordinaryFebruary (principalExample false))
  | .ordinarySequence => interpretationOf library securedDuesCode duesPlan
      .securedDues .securedDues securedDues_every_paragraph (.ordinarySequence (principalExample false))
  | .earlyDiscount => interpretationOf library securedDuesCode duesPlan
      .securedDues .securedDues securedDues_every_paragraph (.earlyDiscount (principalExample false))
  | .advanceDate => interpretationOf library securedDuesCode duesPlan
      .securedDues .securedDues securedDues_every_paragraph (.advanceDate (principalExample false))
  | .countyElection => interpretationOf library securedDuesCode duesPlan
      .securedDues .securedDues securedDues_every_paragraph (.countyElection (principalExample true).election)
  | .securedLandCharge => interpretationOf library securedDuesCode duesPlan
      .securedDues .securedDues securedDues_every_paragraph (.securedLandCharge (principalExample true).election true true 107501 true)
  | .chosenNovember => interpretationOf library securedDuesCode duesPlan
      .securedDues .securedDues securedDues_every_paragraph (.chosenNovember (principalExample true))
  | .chosenFebruary => interpretationOf library securedDuesCode duesPlan
      .securedDues .securedDues securedDues_every_paragraph (.chosenFebruary (principalExample true))
  | .chosenSequence => interpretationOf library securedDuesCode duesPlan
      .securedDues .securedDues securedDues_every_paragraph (.chosenSequence (principalExample true))
  | .noticePeriod => interpretationOf library propertyDelinquencyCode delinquencyPlan
      .propertyDelinquency .propertyDelinquency propertyDelinquency_every_paragraph (.noticePeriod (noticeMarch 13))
  | .securedDecember => interpretationOf library propertyDelinquencyCode delinquencyPlan
      .propertyDelinquency .propertyDelinquency propertyDelinquency_every_paragraph (.securedDecember (BillPayment.mailedBill false true))
  | .securedApril => interpretationOf library propertyDelinquencyCode delinquencyPlan
      .propertyDelinquency .propertyDelinquency propertyDelinquency_every_paragraph (.securedApril BillPayment.revised)
  | .shiftedDay => interpretationOf library propertyDelinquencyCode delinquencyPlan
      .propertyDelinquency .propertyDelinquency propertyDelinquency_every_paragraph (.shiftedDay true [⟨2026,4,10⟩] [⟨2026,4,13⟩] 1080)
  | .ordinaryCost => interpretationOf library propertyDelinquencyCode delinquencyPlan
      .propertyDelinquency .propertyDelinquency propertyDelinquency_every_paragraph (.ordinaryCost ⟨true,.possessory,true,4200,5700⟩)
  | .ordinaryPartial => interpretationOf library propertyDelinquencyCode delinquencyPlan
      .propertyDelinquency .propertyDelinquency propertyDelinquency_every_paragraph (.ordinaryPartial true true 215000 5500 6000)
  | .electedDecember => interpretationOf library propertyDelinquencyCode delinquencyPlan
      .propertyDelinquency .propertyDelinquency propertyDelinquency_every_paragraph (.electedDecember (alternativeBill false))
  | .electedApril => interpretationOf library propertyDelinquencyCode delinquencyPlan
      .propertyDelinquency .propertyDelinquency propertyDelinquency_every_paragraph (.electedApril (alternativeBill true))
  | .electedDay => interpretationOf library propertyDelinquencyCode delinquencyPlan
      .propertyDelinquency .propertyDelinquency propertyDelinquency_every_paragraph (.electedDay true [⟨2026,4,10⟩] [] 960)
  | .electedCost => interpretationOf library propertyDelinquencyCode delinquencyPlan
      .propertyDelinquency .propertyDelinquency propertyDelinquency_every_paragraph (.electedCost ⟨true,.crossSecuredPersonal,false,6200,5700⟩)
  | .electedPartial => interpretationOf library propertyDelinquencyCode delinquencyPlan
      .propertyDelinquency .propertyDelinquency propertyDelinquency_every_paragraph (.electedPartial true true 510000 5500 3800)
  | .deductTaxes => interpretationOf library levyAllocationCode levyPlan
      .levyAllocation .levyAllocation levyAllocation_every_paragraph (.deductTaxes levySample)
  | .disallowTaxes => interpretationOf library levyAllocationCode levyPlan
      .levyAllocation .levyAllocation levyAllocation_every_paragraph (.disallowTaxes 4125 (.foreignOrPossessionIncome true) .federalIncome)
  | .statePropertyTaxes => interpretationOf library levyAllocationCode levyPlan
      .levyAllocation .levyAllocation levyAllocation_every_paragraph (.statePropertyTaxes levySample.schedules false)

def catalog : List Code := [
  .ordinaryNovember, .ordinaryFebruary, .ordinarySequence, .earlyDiscount, .advanceDate,
  .countyElection, .securedLandCharge, .chosenNovember, .chosenFebruary, .chosenSequence,
  .noticePeriod, .securedDecember, .securedApril, .shiftedDay, .ordinaryCost,
  .ordinaryPartial, .electedDecember, .electedApril, .electedDay, .electedCost,
  .electedPartial, .deductTaxes, .disallowTaxes, .statePropertyTaxes]
end TaxLaw.RealtyCollectionsLaw
