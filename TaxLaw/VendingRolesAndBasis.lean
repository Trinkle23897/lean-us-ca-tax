import TaxLaw.TaxableRemainder
import TaxLaw.Vending
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Products
/-! Each batch is homogeneous and consists of actual machine sales.
The phase-in rates use the supplied eligible-food classification. -/
def homogeneous (s : Batch) :=
 s.date.valid && s.unitCents>0 && s.units>0 &&
    (!s.libraryOrContractCopiesByCoinAtLibrary || s.item == .other)

def lowPrice (copiesOrCharity : Bool) (s : Batch) :=
 if copiesOrCharity then libraryOrCharity s else isConsumer s

def consumerAtMachine (library : Bool) (s : Batch) :=
 if homogeneous s then some (lowPrice library s) else none

theorem grants_consumer_status (library : Bool) (s : Batch) (b : Bool) :
 consumerAtMachine library s=some b ↔ homogeneous s ∧
   (b ↔ (library ∧ (s.libraryOrContractCopiesByCoinAtLibrary ∨
                     (s.nonprofitCharityOrEducation ∧ s.unitCents≤15))) ∨
        (¬library ∧ ((s.item≠.other ∧ s.unitCents≤15) ∨
                     (s.item = .coldFood ∧ s.coinUnsortedRandomEqualNoChoice ∧ s.unitCents≤25)))) := by
 cases library <;> simp [consumerAtMachine,lowPrice,isConsumer,libraryOrCharity] <;> grind

def consumerRole (x : Batch) := isConsumer x || libraryOrCharity x || x.qualifies6370
def studentExempt (x : Batch) := x.qualifiesSchoolMeal && x.item != .other
def basicPercent (s : Batch) :=
 if s.item == .other || s.item == .otherHotFood then 100 else fractionTaxable s.date.year

def fractionDue (s : Batch) :=
 if s.date.year≥1988 && homogeneous s then some (vendingRule s) else none

theorem machine_exceptions (s : Batch) (v : Vendor) :
 fractionDue s=some v ↔ s.date.year≥1988 ∧ homogeneous s ∧
    ((consumerRole s ∧ v = .consumer) ∨
     (¬consumerRole s ∧ ((studentExempt s ∧ v = .exempt) ∨
          (¬studentExempt s ∧ v = .retailer (basicPercent s))))) := by
 unfold fractionDue vendingRule
 cases m : s.item <;> simp [consumerRole,studentExempt,basicPercent,m] <;> grind

theorem phased_food_percent (y : Nat) (h : 1988≤y) (pc : Nat) :
 fractionTaxable y=pc ↔
 (y=1988 ∧ pc=77) ∨ (y=1989 ∧ pc=55) ∨ (y≥1990 ∧ pc=33) := by
 simp [fractionTaxable];grind

def libraryCopies : Batch :=
 {candies 50 with item:=.other,coinUnsortedRandomEqualNoChoice:=false,libraryOrContractCopiesByCoinAtLibrary:=true}
end TaxLaw.SaleExemptionsLaw
