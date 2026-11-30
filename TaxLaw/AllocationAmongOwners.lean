import TaxLaw.IncomeOfHolderOfPower

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AllocationAmongOwnersFacts where
  | secUS_672 (facts : OwnerInstrument)
  | secUS_673 (facts : OwnerInstrument)
  | secUS_674 (facts : OwnerInstrument)
  | secUS_675 (facts : OwnerInstrument)
  | secUS_676 (facts : OwnerInstrument)
  | secUS_677 (facts : OwnerInstrument)
  | secUS_678 (facts : OwnerInstrument)
  | secUS_679 (facts : History679)
  deriving Repr, ToJson, FromJson

def trustOwnersPlan : AllocationAmongOwnersFacts → Plan Effect
  | .secUS_672 x => ⟨"US:672",OwnerInstrument.tests672 x⟩
  | .secUS_673 x => ⟨"US:673",OwnerInstrument.tests673 x⟩
  | .secUS_674 x => ⟨"US:674",OwnerInstrument.tests674 x⟩
  | .secUS_675 x => ⟨"US:675",OwnerInstrument.tests675 x⟩
  | .secUS_676 x => ⟨"US:676",OwnerInstrument.tests676 x⟩
  | .secUS_677 x => ⟨"US:677",OwnerInstrument.tests677 x⟩
  | .secUS_678 x => ⟨"US:678",OwnerInstrument.tests678 x⟩
  | .secUS_679 x => ⟨"US:679",History679.lines x⟩

def trustOwnersRule := readPlan trustOwnersPlan
theorem trustOwners_cases (k : String) (x : AllocationAmongOwnersFacts) (v : Judgments Effect) :
    resolve (trustOwnersRule k) x = some v ↔ permits (trustOwnersRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
