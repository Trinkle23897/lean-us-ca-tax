import TaxLaw.ReadingEveryParagraph
import TaxLaw.RetrofitSpecifications
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
-- Worksheet for ONE item at one dwelling with no other current items.
-- Enter all other occupants' eligible dollars for the same item, if any.
-- The annual sole-occupant inventory uses PersonalCredit.retrofit separately.
def limitForItem : RetrofitClass → Nat
 | .door => 250
 | .insulation => 1200
 | .audit => 150
 | .heatPump | .heatingWaterPump | .biomass => 2000
 | _ => 600

def allocatedItem (ours others limit : Nat) :=
  let total := ours+others
  if 3*total>10*limit then roundedRatio (limit*ours,total)
  else PersonalCredit.thirty ours

def earnedC (x : ImproveHome) :=
  let part := PersonalCredit.expenseC (formC x)
  let cap := limitForItem x.item
  min cap (allocatedItem part (x.otherOccupantsShareIfOnlyItem.getD 0) cap)

def appliedC (x : ImproveHome) := min x.section26Available (earnedC x)
def passC (x : ImproveHome) := PersonalCredit.allowedWork (formC x)

def lineBreakers (elect : Bool) : ImproveHome :=
  let s : PerformanceC :=
     {compliesWithNationalElectricCode:=true,amps:=200,actuallyEnablesOtherItem:=true,
      linkedMachineAtoCAllowed:=true,companionInService:=some ⟨2025,6,1⟩,
      electedLaterConsecutiveYearAndNoPriorCredit:=elect}
  ⟨.panel,⟨2024,9,1⟩,true,false,false,true,true,true,true,s,
   ⟨true,true,true,true,false,false,true⟩,⟨1900,500,0,0,0,.direct,10000⟩,200,false,none,750⟩

def sharedDoor (others : Nat) : ImproveHome :=
  let x := lineBreakers false
  {x with
    item := .door, technical := {energyStarDoor:=true}, placedOrAuditPaid:=⟨2025,2,10⟩,
    costsForThisDwelling:={x.costsForThisDwelling with system:=400}, subsidizedEnergyFinancingWithinNet:=0,
    otherOccupantsShareIfOnlyItem:=some others}

theorem consecutive_panel :
    appliedC (lineBreakers true)=600 ∧
    appliedC (lineBreakers false)=0 ∧
    appliedC {lineBreakers true with technical:={(lineBreakers true).technical with amps:=199}}=0 :=
    by decide +kernel

theorem door_allocation :
    appliedC (sharedDoor 600)=100 ∧ appliedC (sharedDoor 400)=120 :=
    by decide +kernel

theorem item_and_tax_ceilings (u : ImproveHome) :
    appliedC u ≤ limitForItem u.item ∧ appliedC u ≤ u.section26Available := by
  dsimp only [appliedC,earnedC]
  omega

theorem no_allowance_when_rejected (x : ImproveHome) (h : passC x=false) :
    appliedC x=0 := by
  have cost : PersonalCredit.expenseC (formC x)=0 := by
    unfold passC at h
    simp [PersonalCredit.expenseC,h]
  have allocated (others cap : Nat) : allocatedItem 0 others cap=0 := by
    simp only [allocatedItem, Nat.zero_add]
    split
    · by_cases zero : others=0
      · simp [roundedRatio,zero]
      · simpa only [roundedRatio,Nat.mul_zero,Nat.zero_add] using
          Nat.div_eq_of_lt (show others<2*others by omega)
    · rfl
  simp [appliedC,earnedC,cost,allocated]
end TaxLaw.HouseholdCreditsLaw
