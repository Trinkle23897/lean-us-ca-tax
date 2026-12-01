import TaxLaw.ReviewNavigation

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

abbrev Findings := List (Norm Effect)
def give (e : Effect) := clause True False e
def whenTrue (b : Bool) (e : Effect) := clause b False e
def exceptWhen (b exception : Bool) (e : Effect) := clause b exception e
def test (what : String) (b : Bool) := give (.finding what b)

def withFact {α : Type} (label : String) (input : Option α) (f : α → Findings) : Findings :=
  match input with
  | none => [give (.missing label)]
  | some x => f x

def follow {α : Type} [Repr α] [ToJson α] [FromJson α] (label : String)
    (f : α → Findings) (sample : α) :=
  rule (fun x : Option α => withFact label x f) (some sample)

def reportedDate (label : String) (date : Option Date) :=
  withFact label date (fun d => [give (.date d)])

end TaxLaw.ReviewFederal
