import TaxLaw.InteragencyPurpose
namespace TaxLaw.Checkoff
open SourceReading Procedure Merchants Lean
inductive Fund where
  | seniors | dementia | endangered | breast | firefighters | food | officers | cancer
  | supplies | parks | coast | animals | advocacy | wildlife | mental | als | pediatric | parkinson
  deriving Repr,DecidableEq,ToJson,FromJson
def Fund.code : Fund → Nat
  | .seniors => 400
  | .dementia => 401
  | .endangered => 403
  | .breast => 405
  | .firefighters => 406
  | .food => 407
  | .officers => 408
  | .cancer => 413
  | .supplies => 422
  | .parks => 423
  | .coast => 424
  | .animals => 431
  | .advocacy => 438
  | .wildlife => 439
  | .mental => 445
  | .als => 447
  | .pediatric => 448
  | .parkinson => 449
structure Gift where
  selected : Fund
  designated : Nat
  deriving Repr,DecidableEq,ToJson,FromJson
def total (all : List Gift) := (all.map Gift.designated).sum
/-- Exact shares in units of 1/total dollar. No implied priority or remainder policy. -/
def proportional (available : Nat) (all : List Gift) :=
  all.map (fun q => q.designated * min available (total all))
private theorem mass (all : List Gift) (k : Nat) :
    (all.map (fun q => q.designated*k)).sum=total all*k := by
  induction all with
  | nil => simp [total]
  | cons q more ih => simp [total,ih,Nat.add_mul]
theorem pro_rata_exact (available : Nat) (all : List Gift) :
    (proportional available all).sum = total all * min available (total all) := mass _ _
def allocate : Article "CA:18871" :=
 ⟨direct (fun q : Nat × List Gift => q.2.length>1 && q.1 < total q.2)
   (fun (a,x) => (proportional a x,total x))⟩
def passCost := 195
def applyPass (received : Bool) (amount : Nat) := if received then amount - passCost else amount
theorem pass_only (p : Nat) (h : passCost ≤ p) : applyPass true p + passCost = p :=
   Nat.sub_add_cancel h
structure Choice where
  onOriginal : Bool
  gift : Gift
  availableWithPayments : Nat
  seniorCapWithoutPhaseout : Nat
  seniorCreditReported : Nat
def validSenior (d maxCredit reported paid : Nat) :=
  d ≤ maxCredit && d ≤ reported && d ≤ paid
def within (x : Choice) (f : Fund) :=
  x.onOriginal && x.gift.selected == f && x.gift.designated > 0 && x.availableWithPayments > 0 &&
   (f != .seniors || validSenior x.gift.designated x.seniorCapWithoutPhaseout
      x.seniorCreditReported x.availableWithPayments)
def election (f : Fund) := direct (fun x : Choice => within x f)
  (fun x => (f.code,x.gift.designated,"Irrevocable. Subject to allocation and deduction limits."))
def election400 : Article "CA:18771" :=
  ⟨election .seniors⟩
def election401 : Article "CA:18763" :=
  ⟨election .dementia⟩
def election403 : Article "CA:18741" :=
  ⟨election .endangered⟩
def election405 : Article "CA:18793" :=
  ⟨election .breast⟩
def election406 : Article "CA:18801" :=
  ⟨election .firefighters⟩
def election407 : Article "CA:18851" :=
  ⟨election .food⟩
def election408 : Article "CA:18805" :=
  ⟨election .officers⟩
def election413 : Article "CA:18861" :=
  ⟨election .cancer⟩
def election422 : Article "CA:18895" :=
  ⟨election .supplies⟩
def election423 : Article "CA:18900.1" :=
  ⟨election .parks⟩
def election424 : Article "CA:18745" :=
  ⟨election .coast⟩
def election431 : Article "CA:18901.9" :=
  ⟨election .animals⟩
def election438 : Article "CA:18730" :=
  ⟨election .advocacy⟩
def election439 : Article "CA:18749" :=
  ⟨election .wildlife⟩
def election445 : Article "CA:18857" :=
  ⟨election .mental⟩
def election447 : Article "CA:18882" :=
  ⟨election .als⟩
def election448 : Article "CA:18720" :=
  ⟨election .pediatric⟩
def election449 : Article "CA:18700" :=
  ⟨election .parkinson⟩
end TaxLaw.Checkoff
