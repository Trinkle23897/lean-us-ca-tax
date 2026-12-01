import TaxLaw.CheckCorporateBudgetCreditVersions

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace CapElection

open CreditCeiling (Claims Report Reporting)

def owned (r : Report) (i : Nat) :=
  ((r.portions.filter (·.owner == i)).map (·.ordinaryCarryOr3870Cents)).sum

structure Filed where
  originalRequiredReturn : Bool
  filedStamp : Nat
  extendedDeadline : Nat
  electionOnForm3870AsPrescribed : Bool
  electingForSCorporationItself : Bool
  aggregateElectedCents : Nat
  attachmentsByMember : List (Option Nat)
  deriving Repr, ToJson, FromJson

/-- A separate member form is required only for a positive share. -/
def attachment (f : Filed) (r : Report) (i : Nat) :=
  let printed := (f.attachmentsByMember[i]?).join.getD 0
  printed == owned r i

def complete (q : Claims) (r : Report) (f : Filed) :=
  f.originalRequiredReturn && f.filedStamp ≤ f.extendedDeadline &&
    f.electionOnForm3870AsPrescribed && !f.electingForSCorporationItself &&
    f.aggregateElectedCents == r.ordinaryBlockedCents && r.ordinaryBlockedCents > 0 &&
    (q.reportingUnit == Reporting.alone ||
      (f.attachmentsByMember.length ≤ q.memberCount &&
       (List.range q.memberCount).all (attachment f r)))

def FiledElection (q : Claims) (r : Report) (f : Filed) :=
  ¬f.electingForSCorporationItself ∧ f.originalRequiredReturn ∧ f.electionOnForm3870AsPrescribed ∧
    f.filedStamp ≤ f.extendedDeadline ∧ f.aggregateElectedCents > 0 ∧
    r.ordinaryBlockedCents = f.aggregateElectedCents ∧
    (q.reportingUnit ≠ .alone → f.attachmentsByMember.length ≤ q.memberCount ∧
      ∀ i, i < q.memberCount → (f.attachmentsByMember[i]?).join.getD 0 = owned r i)

theorem elect_all (q : Claims) (r : Report) (f : Filed) :
    complete q r f ↔ FiledElection q r f := by
  simp [complete,FiledElection,attachment,List.all_eq_true]
  grind

inductive Correction where
  | priorCreditOverstatement | carryOverstatement | netTaxAdjustment | audit
  | refundClaim | other
  deriving Repr, ToJson, FromJson

structure Request where
  asFirstFiled : Claims
  filedElection : Option Filed
  redetermined : Option (Correction × Claims)
  member : Nat
  periodsAfterElection : Nat
  sameMemberClaiming : Bool
  taxRemainingCents : Nat
  otherAmountsDueCents : Nat
  annualCreditClaimedInFifthsOfCent : Option Nat
  taxSeparatelyFoundDueOnDisallowanceCents : Nat
  deriving Repr, ToJson, FromJson

def currentClaims (x : Request) := (x.redetermined.map Prod.snd).getD x.asFirstFiled

def consistent (co : Bool) (x : Request) :=
  let a := x.asFirstFiled
  let b := currentClaims x
  x.member < a.memberCount && a.reportingUnit == b.reportingUnit &&
    a.yearBegan == b.yearBegan && a.memberCount == b.memberCount &&
    CreditCeiling.members .budget2024 co a && CreditCeiling.members .budget2024 co b

def SameCohort (co : Bool) (x : Request) :=
  let a := x.asFirstFiled
  let b := currentClaims x
  x.member < a.memberCount ∧ a.yearBegan = b.yearBegan ∧ a.reportingUnit = b.reportingUnit ∧
    a.memberCount = b.memberCount ∧ CreditCeiling.RelatedAccounts .budget2024 co a ∧
    CreditCeiling.RelatedAccounts .budget2024 co b

theorem after_adjustment (co : Bool) (x : Request) : consistent co x ↔ SameCohort co x := by
  simp [consistent,SameCohort,CreditCeiling.proper_unit]
  grind

structure Conversion where
  irrevocable : Bool
  groupConvertedCents : Nat
  memberConvertedCents : Nat
  memberNonconvertedCarryCents : Nat
  memberDeferredProgram4Cents : Nat
  deriving Repr, ToJson, DecidableEq

def deferredFilm (r : Report) (i : Nat) :=
  ((r.portions.filter (·.owner == i)).map (·.filmRefundDeferredTo2027Cents)).sum

def convert (x : Request) (original now : Report) : Conversion :=
  let chosen := x.filedElection.any (complete x.asFirstFiled original)
  let amount := owned now x.member
  let converted := if chosen then amount else 0
  ⟨chosen,if chosen then now.ordinaryBlockedCents else 0,converted,amount-converted,
    deferredFilm now x.member⟩

def AllOrNone (x : Request) (first now : Report) (v : Conversion) :=
  (v.irrevocable ↔ ∃ f, x.filedElection = some f ∧ FiledElection x.asFirstFiled first f) ∧
  v.memberNonconvertedCarryCents + v.memberConvertedCents = owned now x.member ∧
  (v.irrevocable → v.memberNonconvertedCarryCents = 0 ∧ v.groupConvertedCents = now.ordinaryBlockedCents) ∧
  (¬v.irrevocable → v.groupConvertedCents + v.memberConvertedCents = 0) ∧
  v.memberDeferredProgram4Cents = deferredFilm now x.member

theorem group_and_owners (x : Request) (a b : Report) (v : Conversion) :
    convert x a b = v ↔ AllOrNone x a b v := by
  have election : x.filedElection.any (complete x.asFirstFiled a) ↔
      ∃ f, x.filedElection = some f ∧ FiledElection x.asFirstFiled a f := by
    cases x.filedElection <;> simp [elect_all]
  cases v
  simp [convert,AllOrNone,←election]
  grind

end CapElection
end TaxLaw.CheckCorporate
