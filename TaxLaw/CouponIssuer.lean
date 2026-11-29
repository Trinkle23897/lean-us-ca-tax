import TaxLaw.AnnualMoves
import TaxLaw.PrivateActivity
namespace TaxLaw.Coupon
open Lean
-- §103(c). Treat a legally established political subdivision like
-- its state, including D.C. and U.S. possessions. Tribal bonds
-- need separate evidence. A state classification alone is not §103(a).
inductive Area where | california | otherState | dc | possession
  deriving Repr,DecidableEq,FromJson,ToJson
inductive Issuer where
  | government (area : Area)
  | subdivision (area : Area)
  | tribalOrSpecial | other
  deriving Repr,DecidableEq,FromJson,ToJson

def place : Issuer → Option Area
  | .government p | .subdivision p => some p
  | _ => none

def municipal (issuer : Issuer) (b : Alt.Bond) : Option Bool :=
  if issuer == .tribalOrSpecial then none else
  some (Alt.exempt103 {b with stateLocalDebt := (place issuer).isSome})

theorem municipal_exclusion (whereIssued : Issuer) (b : Alt.Bond) :
    municipal whereIssued b = some true ↔ (place whereIssued).isSome ∧ ¬Alt.bars103 b := by
  cases whereIssued <;> simp [municipal,place,Alt.exempt103,Alt.bars103,Alt.privateQualified] <;> grind

inductive CaliforniaResult where
  | otherBasisRequired | exemptInterest | formerD | definitionsOnly | unresolved
  deriving Repr,DecidableEq,ToJson

def caRule (issuer : Issuer) (separatedEverAfterIssue : Bool)
    (_privatePayment _privateSecurity _publicImprovements : Bool)
    (reading : Interpretation) : CaliforniaResult :=
  if place issuer != some .california then .otherBasisRequired else
  if !separatedEverAfterIssue then .exemptInterest else
    match target from1286_d reading with
    | none => .unresolved
    | some k => if k == "c" then .formerD else .definitionsOnly

theorem independent_financing (i : Issuer) (split a b c : Bool) (r : Interpretation) :
    caRule i split a b c r = caRule i split (!a) (!b) (!c) r ∧
    (caRule i split a b c r = .exemptInterest ↔ place i = some .california ∧ ¬split) := by
  constructor
  · rfl
  · unfold caRule; grind

theorem republication (r : Interpretation) :
    trace from1272_d = ("US:1272","d","c") ∧ trace from1286_d = ("US:1286","d","c") ∧
    from1272_d.before.body = from1272_d.after.body ∧
    from1286_d.before.body = from1286_d.after.body ∧
    (caRule (.subdivision .california) true false false false r = .formerD ↔
      r = .formerTextConfirmed) ∧
    (r = .unresolved → caRule (.subdivision .california) true false false false r = .unresolved) := by
  refine ⟨rfl,rfl,from1272_d.text,from1286_d.text,?_⟩
  cases r <;> decide +kernel

-- §1286(d). A physical coupon is unnecessary. A later
-- reference-basis transferee keeps the deemed issue particulars.
inductive Asset where | principal | coupon
  deriving Repr,DecidableEq,ToJson,FromJson

def detached (indebtedness separatedUnpayableInterestRight _paper : Bool) :=
  indebtedness && separatedUnpayableInterestRight

def purchase (acquisition referenceBasis : Bool) := acquisition && !referenceBasis

theorem inherited_basis (debt split paper carry : Bool) :
    detached debt split paper = detached debt split false ∧
      (purchase true carry = true ↔ ¬carry) := by simp [detached,purchase]
end TaxLaw.Coupon
