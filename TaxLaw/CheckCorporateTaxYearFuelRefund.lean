import TaxLaw.CheckCorporateSalesDates

namespace TaxLaw.CheckCorporate.YearExcise
open Lean StatutoryCheck
open California (Date)
inductive Fuel where
  | diesel | kerosene | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure Removal where
  day : Date
  fuel : Fuel
  removedFromApprovedTerminal : Bool
  exemptUnder4082a : Bool
  unrecovered4081Cents : Nat
  deriving Repr, ToJson, FromJson

def qualifies (x : Removal) :=
  20251231 ≤ x.day.stamp && (x.fuel == .diesel || x.fuel == .kerosene) &&
  x.removedFromApprovedTerminal && x.exemptUnder4082a && 0 < x.unrecovered4081Cents

def Covered (x : Removal) :=
  x.fuel ≠ .other ∧ x.day.stamp > 20251230 ∧ x.unrecovered4081Cents ≠ 0 ∧
  x.removedFromApprovedTerminal ∧ x.exemptUnder4082a

theorem coverage (x : Removal) : qualifies x ↔ Covered x := by
  cases f : x.fuel <;> simp [qualifies,Covered,f] <;> grind

def exampleRemoval : Removal := ⟨⟨2025,12,31⟩,.diesel,true,true,122000⟩

namespace Refund

structure Facts where
  removal : Removal
  claimantMadeRemoval : Bool
  claimantLiableAndPaid4081ToIRS : Bool
  furnishedRequiredReport : Bool
  timelyAfterRemoval : Bool
  establishedToSecretary : Bool
  deriving Repr, ToJson, FromJson

structure Result where
  payableToRemoverCents : Nat
  interestCents : Nat
  excessiveClaimsSubjectTo6675 : Bool
  deriving Repr, DecidableEq, ToJson

def valid (x : Facts) : Bool :=
  salesYear x.removal.day

def missing := "2025 removal date"

def result (x : Facts) : Result :=
  ⟨x.removal.unrecovered4081Cents,0,true⟩

def Terms (x : Facts) (z : Result) : Prop :=
  z.payableToRemoverCents = x.removal.unrecovered4081Cents ∧
  z.interestCents = 0 ∧ z.excessiveClaimsSubjectTo6675

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  cases z; simp [result,Terms,eq_comm]

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess (qualifies x.removal && x.claimantMadeRemoval && x.claimantLiableAndPaid4081ToIRS &&
      x.furnishedRequiredReport && x.timelyAfterRemoval && x.establishedToSecretary) false (result x))

def Law (x : Facts) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination (x.timelyAfterRemoval ∧ x.establishedToSecretary ∧ Covered x.removal ∧
      x.claimantMadeRemoval ∧ x.claimantLiableAndPaid4081ToIRS ∧ x.furnishedRequiredReport) False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp [coverage]; grind) (by simp) (effect x) y

def payer : Facts := ⟨exampleRemoval,true,true,true,true,true⟩

def regime : Rule := rule Law run agrees payer
theorem only_last_day :
    run {payer with removal := {exampleRemoval with day := ⟨2025,12,30⟩}} = .outside ∧
    run payer = .ordinary ⟨122000,0,true⟩ ∧
    run {payer with claimantLiableAndPaid4081ToIRS := false} = .outside ∧
    run {payer with removal := {exampleRemoval with unrecovered4081Cents := 0}} = .outside := by decide +kernel

end Refund


namespace TrustFund

structure Facts where
  taxAtLUSTFinancingRate : Bool
  exempt4081Under4082f2 : Bool
  exempt4041dUnderLastSentence5 : Bool
  increaseZeroUnder4082e2 : Bool
  removal : Option Removal
  deriving Repr, ToJson, FromJson

def valid (x : Facts) : Bool :=
  x.removal.all (fun r => salesYear r.day)

def missing := "Removal day in 2025 when relying on the fourth exception"

def result (x : Facts) : Bool :=
  x.taxAtLUSTFinancingRate && !(x.exempt4081Under4082f2 ||
    x.exempt4041dUnderLastSentence5 || x.increaseZeroUnder4082e2 || x.removal.any qualifies)

def Terms (x : Facts) (z : Bool) : Prop :=
  z ↔ x.taxAtLUSTFinancingRate ∧ ¬ x.exempt4081Under4082f2 ∧
    ¬ x.exempt4041dUnderLastSentence5 ∧ ¬ x.increaseZeroUnder4082e2 ∧
    ¬∃ r, x.removal = some r ∧ Covered r

theorem effect (x : Facts) (z : Bool) : result x = z ↔ Terms x z := by
  cases h : x.removal <;> cases z <;> simp [result,Terms,h,←coverage] <;> grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Bool) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Bool) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨true,false,false,false,some exampleRemoval⟩


end TrustFund


namespace Excess

inductive Claim where
  | gasoline6416a4 | farm6420 | offHighway6421 | fuel6427 | removal6435 (day : Date)
  deriving Repr, DecidableEq, ToJson, FromJson
structure Facts where
  category : Claim
  claimed : Nat
  allowable : Nat
  disallowedPortionActuallyPaid : Nat
  reasonableCauseShown : Bool
  lastDayToFileClaim : Date
  deriving Repr, ToJson, FromJson

inductive Tax where
  | as4081 | as4041Or4081
  deriving Repr, DecidableEq, ToJson
structure Result where
  excess : Nat
  penalty : Nat
  assessAgainstClaimant : Nat
  assessAs : Tax
  assessmentYears : Nat
  fromLastStatutoryDay : Date
  additionalToAnyCriminalPenalty : Bool
  deriving Repr, DecidableEq, ToJson

def commenced : Claim → Bool
  | .removal6435 day => day.stamp ≥ 20251231
  | _ => true

def valid (x : Facts) : Bool :=
  x.lastDayToFileClaim.valid && x.disallowedPortionActuallyPaid ≤ x.claimed-x.allowable &&
    match x.category with
    | .removal6435 d => salesYear d
    | _ => true

def missing := "Removal date, legally prescribed last claim day and paid portion within the excessive claim"

def result (x : Facts) : Result :=
  let excess := x.claimed - x.allowable
  let penalty := if excess == 0 || x.reasonableCauseShown then 0 else max (2*excess) 1000
  ⟨excess,penalty,x.disallowedPortionActuallyPaid + penalty,
   if x.category == .fuel6427 then .as4041Or4081 else .as4081,3,x.lastDayToFileClaim,true⟩

def Terms (x : Facts) (z : Result) : Prop :=
  z.excess + min x.allowable x.claimed = x.claimed ∧
  (if x.reasonableCauseShown ∨ x.claimed ≤ x.allowable then z.penalty = 0
   else if z.excess < 500 then z.penalty = 1000 else z.penalty = z.excess * 2) ∧
  z.assessAgainstClaimant = z.penalty + x.disallowedPortionActuallyPaid ∧
  z.assessAs = (if x.category = .fuel6427 then .as4041Or4081 else .as4081) ∧
  z.assessmentYears = 3 ∧ z.fromLastStatutoryDay = x.lastDayToFileClaim ∧
  z.additionalToAnyCriminalPenalty

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  cases z
  simp [result,Terms] <;> grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess (commenced x.category) x.reasonableCauseShown (result x))

def Law (x : Facts) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination (∀ d, x.category = .removal6435 d → 20251231 ≤ d.stamp) x.reasonableCauseShown (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by cases x.category <;> simp [commenced]) Iff.rfl (effect x) y

def regime : Rule := rule Law run agrees ⟨.removal6435 ⟨2025,12,31⟩,122499,122000,200,false,⟨2028,10,31⟩⟩
theorem distinct_claim_and_payment :
    let x : Facts := ⟨.farm6420,4000,3300,0,false,⟨2026,4,15⟩⟩
    (result x).assessAgainstClaimant = 1400 ∧
    (result { x with reasonableCauseShown := true, disallowedPortionActuallyPaid := 100 }).assessAgainstClaimant = 100 := by decide +kernel

end Excess

end TaxLaw.CheckCorporate.YearExcise
