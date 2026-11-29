import TaxLaw.CaliforniaBusinessMethodDates
import TaxLaw.CapitalExpenses
namespace TaxLaw.AnnualTaxLaw
open Lean
open Accounts
deriving instance Repr,ToJson,FromJson for Interest.Method,Overhead.Production,Overhead.Method

def receiptsValid (xs : List Interest.Receipts) :=
 xs.length≤3 && xs.all (fun r => 0<r.months && r.months≤12 && r.returnsAndAllowances≤r.gross)

def cashTest (x : Interest.Method) : Option (Bool × Bool) :=
 if receiptsValid x.prior then some (Interest.small x.prior, Interest.mustChange x) else none

theorem receipts_and_shelters (x : Interest.Method) (v : Bool × Bool) :
    cashTest x=some v ↔ receiptsValid x.prior ∧
      (v.1=true ↔ (x.prior.map Interest.annual).sum≤31000000*27720*x.prior.length) ∧
      (v.2=true ↔ x.prohibitedShelter ∨
          (x.cOrTaxableTrustOrCPartnerAfterServiceRule ∧ ¬x.farming ∧ ¬x.qualifiedService ∧ ¬v.1)) := by
  obtain ⟨p,f⟩:=v
  simp [cashTest,Interest.mustChange,Interest.cashProhibited,Interest.small];grind

def accrual447 (x : Agriculture) := if validFarming x then some (requireAccrual x) else none

theorem a_large_farm_partner (x : Agriculture) (v : Books) :
    accrual447 x=some v ↔ validFarming x ∧
      Rules.Clauses ((x.trade=.fruitOrNuts ∨ x.trade=.crops ∨ x.trade=.livestock) ∧
          ∃ p∈x.corporatePersonsNotS, Interest.small p=false)
        (x.grandfatherConditions ∧ x.historicAnnualAccrual ∧ 12≤x.harvestMonths)
        .no447 .accrual .annualAllowed v := by
  simp [accrual447,requireAccrual,specialFarming,Rules.Clauses];grind

def uniformCost (x : Overhead.Production) :=
  if receiptsValid x.prior then some (Overhead.uniform x) else none

def InterestToCapital (x : Overhead.Production) : Prop :=
  x.producedRealOrTangiblePersonal ∧ (x.longLife ∨ 24<x.productionMonthsExcludingExceptedAging ∨
    (12<x.productionMonthsExcludingExceptedAging ∧ 1000000<x.productionEstimatedCost))
instance (x : Overhead.Production) : Decidable (InterestToCapital x) := by unfold InterestToCapital; infer_instance

theorem production_interest_and_exemption (x : Overhead.Production) (v : Nat) :
    uniformCost x=some v ↔ receiptsValid x.prior ∧
      Rules.Clauses (x.producedRealOrTangiblePersonal ∨ x.acquiredInventoryPropertyForResale)
        ((¬x.shelter ∧ Interest.small x.prior) ∨ x.specialStatutoryExceptionApplies)
        0 (x.directCost+x.allocableIndirectNoninterest+
           if InterestToCapital x then x.productionInterestAfterAllocation else 0) 0 v := by
  have i : Overhead.interest x ↔ InterestToCapital x := by
    simp [Overhead.interest,InterestToCapital,or_assoc]
  simp [uniformCost,Overhead.uniform,Overhead.cost,Overhead.additionalInterest,
    Overhead.covered,Overhead.excluded,Overhead.small,Rules.Clauses,i];grind

def inventoryAlternative (x : Overhead.Method × Overhead.Production) :=
  if receiptsValid x.2.prior then some (Overhead.small x.2,Overhead.inventoryException x.1 x.2) else none

theorem exception_then_alternative (x : Overhead.Method × Overhead.Production) (v : Bool × Bool) :
    inventoryAlternative x=some v ↔ receiptsValid x.2.prior ∧
      (v.1=true ↔ ¬x.2.shelter ∧ Interest.small x.2.prior) ∧
      (v.2=true ↔ v.1 ∧ (x.1=.nonIncidental ∨ x.1=.conformsAFS ∨ x.1=.conformsBooksWithoutAFS)) := by
  rcases x with ⟨m,p⟩
  rcases v with ⟨a,b⟩
  cases m <;> simp [inventoryAlternative,Overhead.small,Overhead.inventoryException] <;> grind

def size2025 (over : Nat) : List Interest.Receipts :=
  [⟨6,15500001,1⟩,⟨12,31000000,0⟩,⟨12,31000000+over,0⟩]
def method2025 (over : Nat) : Interest.Method := ⟨false,true,false,false,size2025 over⟩
def farmGroup (over : Nat) : Agriculture := ⟨.crops,[size2025 0,size2025 over],true,11,true⟩
def plantCost (over : Nat) : Overhead.Production :=
  ⟨true,false,false,size2025 over,false,200000,50000,12500,false,13,1000001⟩
end TaxLaw.AnnualTaxLaw
