import TaxLaw.DealerAdvance
namespace TaxLaw.Preparers
open SourceReading Procedure Merchants Lean
inductive Kind where
  | subS | partnerReturn | partnerTracking
  deriving Repr,DecidableEq,ToJson,FromJson
structure Notice where
  requiredAndLateOrIncomplete : Bool
  continuingMonthsIncludingFraction : Nat
  causeOrRecognizedRelief : Bool
  deriving Repr,ToJson,FromJson
structure Nonfiling where
  kind : Kind
  yearEndUnique : Nat
  leftBeforeEndUnique : Nat
  us : Notice
  ca : Notice
  requiredIn2026For2025 : Bool
  deriving Repr,ToJson,FromJson
def duration (n : Notice) :=
  if n.requiredAndLateOrIncomplete && !n.causeOrRecognizedRelief then min 12 n.continuingMonthsIncludingFraction else 0
def number (q : Nonfiling) := q.yearEndUnique+q.leftBeforeEndUnique
def entityFee (us : Bool) (x : Nonfiling) :=
  if us then 255*duration x.us*number x else
  if x.kind == .partnerTracking then 0 else 18*duration x.ca*number x
def filing (us subS : Bool) := direct
  (fun x : Nonfiling => x.requiredIn2026For2025 && (x.kind == .subS) == subS &&
    (us || x.kind != .partnerTracking)) (entityFee us)
def partnership : Article "US:6698" := ⟨filing true false⟩
def sReturn : Article "US:6699" := ⟨filing true true⟩
def stateP : Article "CA:19172" := ⟨filing false false⟩
def stateS : Article "CA:19172.5" := ⟨filing false true⟩
theorem capped (n : Notice) : duration n ≤ 12 := by unfold duration; split <;> omega
theorem owners_entire_year (x : Nonfiling) :
    entityFee true {x with leftBeforeEndUnique := x.leftBeforeEndUnique+1} =
      entityFee true x + 255*duration x.us := by simp [entityFee,number,Nat.mul_add,Nat.add_assoc]
structure Entity where
  usDollars : Nat
  ftbDollars : Nat
  imposedOnEntityBeforeOtherCharges : Nat
  deriving Repr,DecidableEq,ToJson
def businessReturns (x : Nonfiling) : Except String Entity := do
  if !x.requiredIn2026For2025 || number x == 0 || (x.kind == .partnerTracking && x.ca.requiredAndLateOrIncomplete) then
    throw "Need independent deadlines and non-overlapping owner counts. The partnership tracking report charge here is federal."
  let a := entityFee true x
  let b := entityFee false x
  return ⟨a,b,a+b⟩
def pool (gone n : Nat) (cause : Bool) : Nonfiling :=
  ⟨.partnerReturn,3,gone,⟨true,n,cause⟩,⟨true,n,false⟩,true⟩
end TaxLaw.Preparers
