import TaxLaw.ExemptTradeExceptions
namespace TaxLaw.EntityIncomeLaw
open Lean
open TaxExempt (Financed Bucket)

structure ChurchLet where
  landlordExemptChurch : Bool
  exemptFunctionChurchProperty : Bool
  rentFromOtherExemptChurch : Bool
  indirect : Bool
  proceeds : Nat
  deriving Repr,FromJson,ToJson

def caChurches (x : ChurchLet) :=
   x.landlordExemptChurch && x.exemptFunctionChurchProperty && x.rentFromOtherExemptChurch

def protectedRent (x : ChurchLet) :=
   if caChurches x then x.proceeds else 0

theorem rent_exclusion (x : ChurchLet) (v : Nat) :
    some (protectedRent x)=some v ↔
    (x.landlordExemptChurch ∧ x.exemptFunctionChurchProperty ∧ x.rentFromOtherExemptChurch ∧ v=x.proceeds) ∨
    (¬(x.landlordExemptChurch ∧ x.exemptFunctionChurchProperty ∧ x.rentFromOtherExemptChurch) ∧ v=0) := by
   simp [protectedRent,caChurches]; grind

theorem indirect_rent (x : ChurchLet) :
   protectedRent {x with indirect:=true} = protectedRent {x with indirect:=false} := rfl

/-- P.L. 100-203 §10214 uses distinct acquisition dates for the
    partnership's property and the partnership interest. -/
structure DebtLaw where
   yearBegan : Nat
   propertyAcquired : Nat
   interestAcquired : Nat
   interestUnderEdCode69980i : Bool
   deriving Repr,FromJson,ToJson

structure Commencement where
   propertyWithinDateWindow : Bool
   interestWithinDateWindow : Bool
   edInterestExcludedAsDebt : Bool
   deriving Repr,ToJson,DecidableEq

/-- Tests of the two California date windows. Whether the federal
    binding-contract exception under §10214(c) applies to an actual
    acquisition is a separate determination. -/
def partnershipDebt (x : DebtLaw) : Commencement :=
   ⟨x.yearBegan≥1990 && x.propertyAcquired>19871013,
    x.yearBegan≥1990 && x.interestAcquired>19871013,x.interestUnderEdCode69980i⟩

theorem acquisition_and_participation (x : DebtLaw) (v : Commencement) :
   some (partnershipDebt x)=some v ↔
    (v.propertyWithinDateWindow ↔ x.yearBegan≥1990 ∧ x.propertyAcquired≥19871014) ∧
    (v.interestWithinDateWindow ↔ x.yearBegan≥1990 ∧ x.interestAcquired≥19871014) ∧
     v.edInterestExcludedAsDebt=x.interestUnderEdCode69980i := by
   cases v; simp [partnershipDebt]; grind

def financed (ca : Bool) (x : Financed) :=
   if TaxExempt.validDebt x then some (TaxExempt.financedBucket ca x) else none

def taxableDebt (ca : Bool) (x : Financed) :=
   if x.relatedUseBP<8500 ∧ ¬x.other514Exception ∧ ¬(ca ∧ x.solelyParticipationInterest69980)
     then min x.averageBasis (x.highest12MonthsDisposalDebt.getD x.averageAcquisitionDebt) else 0

theorem related_or_financed (ca : Bool) (x : Financed) (v : Bucket) :
   financed ca x=some v ↔
   0<x.averageBasis ∧ x.relatedUseBP≤10000 ∧
   v.gross=DRD.ratio (taxableDebt ca x) x.averageBasis x.previouslyExcludedGrossUnrelatedShare ∧
   v.costs=DRD.ratio (taxableDebt ca x) x.averageBasis x.matchingExpensesStraightLine := by
   have h : taxableDebt ca x=TaxExempt.debtNumerator ca x := by
       simp [taxableDebt,TaxExempt.debtNumerator];grind
   cases v; simp [financed,TaxExempt.validDebt,TaxExempt.financedBucket,h];grind

def outstanding (sale : Bool) : Financed :=
    ⟨500,70000,if sale then some 90000 else none,125000,false,false,20000,2200⟩

/-- Attribution within a single unrelated activity precedes the
    separate-business zero floor. Directly connected costs assigned
    to one activity cannot reduce another activity's current income. -/
inductive Proceeds where
   | event (item : Activity) (gross directCost : Nat)
   | lease (church : ChurchLet) (personalPortion : Nat)
         (netBasedOrImpermissibleServices : Bool) (connectedTaxableCost : Nat)
   | debt (d : Financed)
   deriving Repr,ToJson,FromJson

def lineItem (ca : Bool) : Proceeds → Option Bucket
   | .event s amount fee =>
        some (if separateTrade ca s && s.regularByEntityOrPartnership then
              ⟨amount,fee⟩ else ⟨0,0⟩)
   | .lease c m faulty cost => if m>c.proceeds then none else
        some (TaxExempt.included ca false (.rent ⟨c.proceeds,m,faulty,caChurches c⟩ cost))
   | .debt d => financed ca d

theorem matched_church_property (q : ChurchLet) (m cost : Nat) (fault : Bool)
   (h : caChurches q) (reasonable : m≤q.proceeds) :
   lineItem true (.lease q m fault cost)=some ⟨0,0⟩ := by
      simp [lineItem,TaxExempt.included,TaxExempt.rentIncluded,h,reasonable]
end TaxLaw.EntityIncomeLaw
