import TaxLaw.StatePayment
namespace TaxLaw.Sanctions
open SourceReading Procedure Merchants Lean
inductive Filer where
  | personal | subS | personalHolding | regularCompany
  deriving Repr,DecidableEq,FromJson,ToJson
structure TaxFigures where
  required : Nat
  shown : Nat
  previouslyAssessedOrCollectedNotShown : Nat
  rebate : Nat
  deriving Repr,ToJson,FromJson
def understated (t : TaxFigures) := t.required + t.rebate - t.shown
def underpaid (t : TaxFigures) := understated t - t.previouslyAssessedOrCollectedNotShown
def balance : Article "US:6664" := ⟨onFacts underpaid⟩
theorem underpaid_le (t : TaxFigures) : underpaid t ≤ understated t := by simp [underpaid]
structure ProtectedItem where
  amount : Nat
  substantialAuthority : Bool
  factsAdequatelyDisclosed : Bool
  reasonableBasisQualified : Bool
  shelter : Bool
  deriving Repr,FromJson,ToJson
def protectedTax (p : ProtectedItem) :=
  if !p.shelter && (p.substantialAuthority || (p.factsAdequatelyDisclosed && p.reasonableBasisQualified))
  then p.amount else 0
theorem no_shelter (p : ProtectedItem) (s : p.shelter) : protectedTax p = 0 := by simp [protectedTax,s]
def corporateTest (us : Bool) (k : Filer) :=
  k == .regularCompany || (!us && k == .personalHolding)
/-- In cents, for whole-dollar inputs. CA has no ordinary §199A deduction. -/
def level (us : Bool) (k : Filer) (claimed199A : Bool) (required : Nat) :=
  if corporateTest us k then
    min (if us then 1000000000 else 500000000) (max (10*required) (if us then 1000000 else 250000))
  else max ((if us && claimed199A then 5 else 10)*required) 500000
theorem lower_corporate (n : Nat) (d : Bool) :
    level false .regularCompany d n ≤ level true .regularCompany d n := by
  simp [level,corporateTest]; omega
def substantial (us : Bool) (k : Filer) (claimed199A : Bool) (t : TaxFigures)
    (protectedHere reportableAdded : Nat) :=
  decide (100*(understated t - protectedHere + reportableAdded) > level us k claimed199A t.required)
def accuracy (us : Bool) := onFacts (fun x : Filer × Bool × TaxFigures × Nat × Nat =>
  substantial us x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
def federal : Article "US:6662" := ⟨accuracy true⟩
def state : Article "CA:19164" := ⟨accuracy false⟩
def teachers : Article "CA:19164.1" :=
 ⟨direct (fun x : Nat × Nat × Nat => x.1 == 2000)
    (fun (_,gross,attributable17052_2) => gross-attributable17052_2)⟩
def fraudPortion (taxpayerReturn authorityProvedFraudThisSpouse : Bool)
    (underpayment shownNonFraudByPreponderance : Nat) :=
  if taxpayerReturn && authorityProvedFraudThisSpouse then underpayment-shownNonFraudByPreponderance else 0
def evasionFinding : Article "US:6663" :=
  ⟨onFacts (fun x : Bool × Bool × Nat × Nat => 75 * fraudPortion x.1 x.2.1 x.2.2.1 x.2.2.2)⟩
def procedures : Article "US:6665" :=
  ⟨onFacts (fun q : Nat × Bool × Bool =>
    let (number,deficiencyPortion,filed) := q
    if number==6651 then deficiencyPortion else if number==6654 || number==6655 then !filed else true)⟩
end TaxLaw.Sanctions
