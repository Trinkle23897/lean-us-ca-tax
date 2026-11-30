import TaxLaw.ShopNotice
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants
inductive AssessmentKind where
  | deficiency | noReturn | jeopardy
  deriving Repr, ToJson, FromJson, DecidableEq

structure AssessmentFacts where
  kind : AssessmentKind
  period : Date
  taxCents : Nat
  statutoryWindowOpen : Bool
  returnsOrAmountUnsatisfactory : Bool
  failedFiling : Bool
  beforeOrdinaryDue : Bool
  businessDiscontinued : Bool
  delayJeopardizesCollection : Bool
  negligenceOrIntentionalDisregard : Bool
  fraudOrIntent : Bool
  vehicleVesselOrAircraftRegisteredOutsideToEvade : Option Nat
  deriving Repr, ToJson, FromJson

def ordinaryAssessment (q : AssessmentFacts) :=
  q.statutoryWindowOpen && (!q.beforeOrdinaryDue || q.businessDiscontinued) &&
  (if q.kind == .deficiency then q.returnsOrAmountUnsatisfactory
   else q.kind == .noReturn && q.failedFiling)

inductive AssessmentEffect where
  | inapplicable
  | mayDetermineFromReturnsOrInformation (amount : Nat)
  | mustEstimateAndDetermine (amount penalty : Nat)
  | immediateDueWithJeopardyNotation (amount : Nat)
  | penalty (cents : Nat)
  | additionalToNonfiling (additional underlying : Nat)
  deriving Repr, ToJson, DecidableEq

def determineTax (k : String) (q : AssessmentFacts) : Option (Resolution AssessmentEffect) := do
  guard q.period.valid
  let deficiency := ordinaryAssessment q && q.kind == .deficiency
  let missing := ordinaryAssessment q && q.kind == .noReturn
  let n := q.taxCents
  let effect (test : Bool) (a : AssessmentEffect) := Resolution.onlyWhen test .inapplicable a
  if k="6481" then return effect deficiency (.mayDetermineFromReturnsOrInformation n)
  if k="6511" then return effect missing (.mustEstimateAndDetermine n (nearest n 10))
  if k="6536" then return effect (q.kind == .jeopardy && q.delayJeopardizesCollection)
                      (.immediateDueWithJeopardyNotation n)
  if k="6484" then return effect (deficiency && q.negligenceOrIntentionalDisregard) (.penalty (nearest n 10))
  if k="6485" then return effect (deficiency && q.fraudOrIntent) (.penalty (nearest n 25))
  if k="6514" then return effect (missing && q.fraudOrIntent) (.additionalToNonfiling (nearest n 25) (nearest n 10))
  guard (k=="6485.1" || k=="6514.1")
  let covered := if k="6485.1" then deficiency else missing
  let vehicle := q.vehicleVesselOrAircraftRegisteredOutsideToEvade
  guard (vehicle.getD 0 ≤ n)
  return effect (covered && vehicle.isSome) (.penalty (nearest (vehicle.getD 0) 50))

inductive AssessmentAmount where
  | interest (kind : AssessmentKind) (inPeriod paid : Date) (taxWithoutPenalty : Nat)
       (annualBPPerMonthOrFraction : List Nat)
  | offset (kind : AssessmentKind) (exercised : Bool) (earlierOverpayment interest6907
       otherUnderpayment penalties interest6591 : Nat)
  deriving Repr, ToJson, FromJson

inductive DeterminationBalance where
  | inapplicable
  | assessmentInterest (fromDay toDay : Date) (principal amount : Nat)
  | discretionaryOffset (applied remainingBill surplus : Nat)
  deriving Repr, ToJson, DecidableEq

def reconcile (credit due : Nat) := DeterminationBalance.discretionaryOffset
  (min credit due) (due-credit) (credit-due)

def determinationBalance (k : String) : ProcedureRule AssessmentAmount DeterminationBalance
  | .interest kind q paid n rates => do
    let start := quarterDue q
    guard (q.valid && paid.valid && (k=="6482" || k=="6513"))
    guard ((paid.stamp≤start.stamp)==rates.isEmpty)
    let applicable := if k="6482" then kind == .deficiency else kind == .noReturn
    return .onlyWhen applicable .inapplicable
      (.assessmentInterest start paid n (Insurers.simpleCents n false rates))
  | .offset kind exercise over accrued tax fine interest => do
    guard (k=="6483" || k=="6512")
    let applicable := if k="6483" then kind == .deficiency else kind == .noReturn
    let credit := over+accrued
    let due := tax+fine+interest
    return ⟨applicable,!exercise,.inapplicable,reconcile credit due,.discretionaryOffset 0 due credit⟩

theorem offset_in_both_accounts (credit due used balance surplus : Nat)
    (h : reconcile credit due = .discretionaryOffset used balance surplus) :
    used+balance=due ∧ used+surplus=credit ∧ (balance=0 ∨ surplus=0) := by
  simp [reconcile] at h
  omega

def determination (kind : AssessmentKind) (fraud : Bool) : AssessmentFacts :=
  ⟨kind,⟨2025,3,31⟩,1200000,true,true,kind == .noReturn,false,false,
     kind == .jeopardy,!fraud,fraud,if fraud then some 800000 else none⟩
def assessmentMonth (kind : AssessmentKind) :=
  AssessmentAmount.interest kind ⟨2025,3,31⟩ ⟨2025,5,1⟩ 1200000 [1100]
def creditAgainstTax (kind : AssessmentKind) :=
  AssessmentAmount.offset kind true 81000 500 74000 7400 310

theorem fraud_and_omission :
  resolve (determineTax "6514") (determination .noReturn true)=some (.additionalToNonfiling 300000 120000) ∧
  resolve (determineTax "6485.1") (determination .noReturn true)=some .inapplicable ∧
  resolve (determineTax "6514.1") (determination .noReturn true)=some (.penalty 400000) ∧
  resolve (determinationBalance "6512") (creditAgainstTax .noReturn)=some (.discretionaryOffset 81500 210 0)
   := by decide +kernel

theorem authority_to_assess (k : String) (x : AssessmentFacts) (v : AssessmentEffect) :
    resolve (determineTax k) x=some v ↔ permits (determineTax k) x v :=
  prescribed_effect (determineTax k) x v

theorem determination_account (k : String) (x : AssessmentAmount) (v : DeterminationBalance) :
    resolve (determinationBalance k) x=some v ↔ permits (determinationBalance k) x v :=
  prescribed_effect (determinationBalance k) x v
end TaxLaw.ReturnsAndCollectionLaw
