import TaxLaw.ReadingEveryParagraph
import California.Year

namespace TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Norm clause)
open Lean

/-- Credits determined here precede the general business credit limit. Fractional
    dollars preserve precision when a form aggregates several employees. -/
inductive CreditEffect where
  | dollars (amount : Nat)
  | cents (amount : Nat)
  | fractionalDollars (numerator denominator : Nat)
  | count (n : Nat)
  | rateBps (points : Nat)
  | instruction (text : String)
  | review (question : String)
  | date (day : California.Date)
  deriving Repr, DecidableEq, ToJson

abbrev CreditRows := List (List (Norm CreditEffect))

def note (b : Bool) (s : String) := clause b False (CreditEffect.instruction s)
def money (b : Bool) (n : Nat) := clause b False (CreditEffect.dollars n)
def fractional (b : Bool) (n d : Nat) := clause b (d=0) (CreditEffect.fractionalDollars n d)

end TaxLaw.BusinessCreditsLaw
