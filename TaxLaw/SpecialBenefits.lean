import TaxLaw.LumpElection
namespace TaxLaw.ReceiptsLaw
open Lean
inductive Use where
  | reduction22c3A | wages32c2 | ira219f1 | foreign911b1 | inclusion86 | other
  deriving Repr,ToJson,FromJson,DecidableEq
def pensionFor : Use → Bool
 | .inclusion86 | .other => false
 | _ => true
theorem specified_uses (x : Use) (v : Bool) :
  some (pensionFor x) = some v ↔
    (v = true ↔ x ∈ [Use.reduction22c3A,.wages32c2,.ira219f1,.foreign911b1]) := by
  cases x <;> cases v <;> decide
-- Procedural availability only. Past years are attributed by
-- generally applicable payment date. A revocation needs consent.
structure PriorYearChoice where
  generallyPayable : California.Date
  taxableYear : Nat
  prescribedTimeAndManner : Bool
  electionAlreadyMade : Bool
  nowRevoking : Bool
  secretaryConsents : Bool
  deriving Repr,ToJson,FromJson
def available86 (x : PriorYearChoice) : Option Bool :=
  if !x.generallyPayable.valid || x.generallyPayable.year > x.taxableYear ||
       (x.nowRevoking && !x.electionAlreadyMade) then none
  else some (x.generallyPayable.year < x.taxableYear && (if x.nowRevoking
    then x.secretaryConsents else x.electionAlreadyMade || x.prescribedTimeAndManner))
theorem irrevocable_without_consent (x : PriorYearChoice) (b : Bool) :
   available86 x = some b ↔ x.generallyPayable.valid ∧ x.generallyPayable.year ≤ x.taxableYear ∧
    (x.nowRevoking → x.electionAlreadyMade) ∧ (b = true ↔
     x.generallyPayable.year < x.taxableYear ∧
      ((x.nowRevoking ∧ x.secretaryConsents) ∨
       (¬x.nowRevoking ∧ (x.electionAlreadyMade ∨ x.prescribedTimeAndManner)))) := by
   simp [available86];grind
end TaxLaw.ReceiptsLaw
