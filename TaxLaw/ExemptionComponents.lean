import TaxLaw.CharityBaseAndCohorts
import TaxLaw.StateRatesAndTables

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

-- Definition and eligibility positions can establish a predicate without
-- authorizing another payment. Independent amount positions are not summed.
def metTest (p : Bool) := taxLine p "Condition at this position satisfied."

def rateAtRow (b : Bool) (n d : Nat) : EstimateLine :=
  [clause b (d=0) (.rate n d)]

def knownDollars (x : Option Nat) : EstimateLine :=
  baseLine x.isSome (x.getD 0)

def fractionAtRow (b : Bool) (nd : Nat × Nat) := fractionLine (b && nd.2>0) nd.1 nd.2

end TaxLaw.IncomeDeductionsLaw
