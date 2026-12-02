import TaxLaw.Households

namespace TaxLaw.ReturnRounding
open TaxCode.Individual

private def wages (n : Nat) (specified : Bool) : Option Wages.Earners :=
  if specified then some ⟨⟨min 176100 n, n⟩, ⟨0, 0⟩⟩ else none

/-- Wages are the only income. The itemized amount is deductible state tax paid. -/
def borrower (pay taxes : Nat) (specified : Bool) : Option (Int × Int × Int) :=
  let h : Household := { filing := .single, head := {age := 35}, wages := pay,
                         studentLoanInterest := 2500, stateLocalTaxes := taxes }
  let x : Personal.Input :=
    { base := { California.Examples.owner with household := h, federalItemize := some true },
      wageBases := wages pay specified }
  (Personal.calculate x).toOption.map fun bill =>
    let l := bill.federal.line
    (l.agi, l.taxableIncome, l.totalTax)

/-- $2,499.50 rounds up. The last dollar of the tax-table band is included. -/
theorem borrower_half_dollar (specified : Bool) :
    borrower 85003 15754 specified = some (82503, 66749, 9594) := by
  cases specified <;> decide +kernel

/-- With the exact ratio 5/15000, the next band applies. -/
theorem borrower_exact_ratio (specified : Bool) :
    borrower 85005 15756 specified = some (82506, 66750, 9605) := by
  cases specified <;> decide +kernel

def parent (interest : Nat) (specified : Bool) : Option (Int × Int × Int × Int) :=
  let h : Household := { filing := .hoh, head := {age := 35}, wages := 1000,
                         taxableInterest := interest, dependents := List.replicate 3 {age := 3} }
  let x : Personal.Input :=
    { base := { California.Examples.owner with household := h, federalItemize := some false },
      wageBases := wages 1000 specified, elections := {childPolicy := .schedule8812} }
  (Personal.calculate x).toOption.map fun bill =>
    let l := bill.federal.line
    (l.totalTax, l.eitc, l.actc, l.refundableCredits)

/-- At the investment limit, EIC absorbs the alternative ACTC calculation.
    Above it, W-2 boxes 4 and 6 total $76.50, reported as $77. -/
theorem three_children_credit (specified : Bool) :
    parent 11950 specified = some (0, 461, 0, 461) ∧
    parent 11951 specified = some (0, 0, 77, 77) := by
  cases specified <;> decide +kernel

end TaxLaw.ReturnRounding
