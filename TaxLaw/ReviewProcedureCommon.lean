import TaxLaw.ReviewEvidence

namespace TaxLaw.ReviewProcedure
open CodeConstructionLaw

abbrev Findings := List (Norm ReviewEvidence.Effect)
def showIf (p : Bool) (e : ReviewEvidence.Effect) := clause p False e

def showDate (d : Option California.Date) (what : String) :=
  showIf true (match d with
    | some day => if day.valid then .date day else .missing what
    | none => .missing what)

end TaxLaw.ReviewProcedure
