import TaxLaw.GroupAuthorityBranches
namespace TaxLaw.CompanyGroupLaw
open Lean
def weightedProperty (x : Valuations) (months : Nat) :=
   if x.beginningAndEndOrEachMonth.length=months then
       some (Multistate.aggregate (observed x).datedAggregateValues,months) else none

def salesAssigned (s : List Multistate.Sale) :=
   (s.map fun x => if Multistate.assigned x.route then
       if x.qualifiesForHalf then Multistate.netPart x else 2*Multistate.netPart x else 0).sum

def properSubtraction (x : FactorItem) :=
   let k := x.attributableToUnapportionedIncomeOrLoss
   k.here≤k.total && k.here≤x.before.here && x.before.here+k.total≤x.before.total+k.here

def branchesRent : LocalCases.Branches (OnBooks) (California.Enterprise.Factor) where
   subject := fun x => x.qualifyingPropertyUsed
   overrideRule := fun x => x.basis.subrentAnnual>x.basis.rentAnnual
   elsewhere := fun _ => some (⟨0,0⟩)
   normal := fun x => some (countedProperty x)
   exceptional := fun _ => none

theorem decideRent (x : OnBooks) :
   propertyEntry x = (branchesRent).assigned x := by
   simp [LocalCases.Branches.assigned,branchesRent,propertyEntry,validProperty,countedProperty];grind

def branchesAverage : LocalCases.Branches (Valuations) (California.Enterprise.Factor × Nat) where
   subject := fun x => 0<x.numberOfMonths && x.numberOfMonths≤12 && x.beginningAndEndOrEachMonth.flatten.all validProperty
   overrideRule := fun x => x.reasonableMonthlyRequirement
   elsewhere := fun _ => none
   normal := fun x => weightedProperty x 2
   exceptional := fun x => weightedProperty x x.numberOfMonths

theorem decideAverage (x : Valuations) :
   propertyPeriod x = (branchesAverage).assigned x := by
   apply optionCases
   rintro ⟨m,n⟩
   rw [equal_duration_denominators]
   cases h : x.reasonableMonthlyRequirement <;> simp [LocalCases.Branches.assigned,branchesAverage,h,weightedProperty] <;> grind

def branchesPay : LocalCases.Branches (Multistate.Pay) (Bool) where
   subject := fun x => x.workedHere
   overrideRule := fun x => x.workedOutside && !x.outsideIncidental
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun x => some (decide (localService x))

theorem decidePay (x : Multistate.Pay) :
   some (Multistate.paidHere x) = (branchesPay).assigned x := by
   have e := (wage_location x _).mp rfl
   simp [LocalCases.Branches.assigned,branchesPay,localService] at *;grind

def branchesEmployees : LocalCases.Branches (List Multistate.Pay) (California.Enterprise.Factor) where
   subject := fun x => !x.isEmpty
   overrideRule := fun _ => false
   elsewhere := fun _ => some (⟨0,0⟩)
   normal := fun x => some (⟨((x.filter (fun p => decide (localService p))).map Multistate.Pay.amount).sum,(x.map Multistate.Pay.amount).sum⟩)
   exceptional := fun _ => none

theorem decideEmployees (x : List Multistate.Pay) :
   some (Multistate.payrollValues x) = (branchesEmployees).assigned x := by
   cases x with
   | nil => rfl
   | cons y l => apply (payroll_compensation _ _).mpr;exact ⟨rfl,rfl⟩

def branchesSales : LocalCases.Branches (List Multistate.Sale) (California.Enterprise.Factor) where
   subject := fun x => x.all usableSale
   overrideRule := fun x => x.isEmpty
   elsewhere := fun _ => none
   normal := fun x => some (⟨salesAssigned x,(x.map fun p => 2*Multistate.netPart p).sum⟩)
   exceptional := fun _ => some (⟨0,0⟩)

theorem decideSales (x : List Multistate.Sale) :
   totalSales x = (branchesSales).assigned x := by
   cases x with
   | nil => rfl
   | cons a l =>
     by_cases h : (a::l).all usableSale
     · simp only [LocalCases.Branches.assigned,branchesSales,h,↓reduceIte]
       exact (sales_without_rounding _ _).mpr ⟨List.all_eq_true.mp h,rfl,rfl⟩
     · simp only [LocalCases.Branches.assigned,branchesSales,totalSales,h,Bool.false_eq_true,↓reduceIte]

def branchesGoods : LocalCases.Branches (Shipment) (Bool × Bool) where
   subject := fun _ => true
   overrideRule := fun x => x.usGovernment
   elsewhere := fun _ => none
   normal := fun x => some ((x.deliveredHere || (x.shippedFromHere && !x.sellerTaxableAtDestination),
          x.deliveredHere || (x.shippedFromHere && !x.sellerTaxableAtDestination && !x.otherMemberTaxableAtDestination)))
   exceptional := fun x => some ((x.shippedFromHere,x.shippedFromHere))

theorem decideGoods (x : Shipment) :
   some (location x) = (branchesGoods).assigned x := by
   cases h : x.usGovernment <;>
    simp only [LocalCases.Branches.assigned,branchesGoods,h,Bool.false_eq_true,↓reduceIte] <;>
    apply (group_destination ..).mpr <;> simp [InState,h,and_assoc]

def branchesStrip : LocalCases.Branches (FactorItem) (California.Enterprise.Factor) where
   subject := fun x => properSubtraction x
   overrideRule := fun x => x.attributableToUnapportionedIncomeOrLoss.total>0
   elsewhere := fun _ => none
   normal := fun x => some (x.before)
   exceptional := fun x => some (⟨x.before.here-x.attributableToUnapportionedIncomeOrLoss.here,
         x.before.total-x.attributableToUnapportionedIncomeOrLoss.total⟩)

theorem decideStrip (x : FactorItem) :
   stripItem x = (branchesStrip).assigned x := by
   apply optionCases
   rintro ⟨a,b⟩
   rw [only_apportioned_net]
   cases h : x.before <;> simp [LocalCases.Branches.assigned,branchesStrip,properSubtraction,h] <;> grind
end TaxLaw.CompanyGroupLaw
