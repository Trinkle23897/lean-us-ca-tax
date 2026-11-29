import TaxLaw.OriginalInterest
namespace TaxLaw.Remedy
open SourceReading Procedure Merchants Lean
structure Tranche where
  onDate : Date
  principal : Nat
  attributableDisputable : Bool
  deriving Repr,ToJson,FromJson
structure Reserve where
  eligibleUnassessedDepositOrdinaryOrder : Bool
  deposited : List Tranche
  usedForTax : Nat
  requestedInWriting : Nat
  jeopardyFound : Bool
  interestUntil : Date
  deriving Repr,ToJson,FromJson
structure Applied where
  interestPaidFrom : Date
  treatedAsPaidWhenDeposited : Nat
  withdrawnAmount : Nat
  heldBalance : Nat
  interestOnReturnedCents : Nat
  deriving Repr,ToJson,DecidableEq
def originalAmount (xs : List Tranche) := (xs.map Tranche.principal).sum
def mustGive (q : Reserve) :=
  if q.jeopardyFound then 0 else min q.requestedInWriting (originalAmount q.deposited-q.usedForTax)
def oneDeposit (used returned below above : Nat) (endDate : Date) (t : Tranche) : Applied :=
  let front := min t.principal (used-below)
  let back := min (t.principal-front) (returned-above)
  let interest := if t.attributableDisputable then accrued true back ⟨t.onDate,endDate⟩ else 0
  ⟨t.onDate,front,back,t.principal-front-back,interest⟩
theorem remains_whole (a b c d : Nat) (e : Date) (t : Tranche) :
   let r := oneDeposit a b c d e t
   r.treatedAsPaidWhenDeposited + r.withdrawnAmount + r.heldBalance = t.principal := by
  simp only [oneDeposit]
  omega
def payOut (x : Reserve) (before : Nat) : List Tranche → List Applied
  | [] => []
  | a::xs => oneDeposit x.usedForTax (mustGive x) before (originalAmount xs) x.interestUntil a ::
    payOut x (before+a.principal) xs
def depositsBeforeAssessment : Article "US:6603" :=
  ⟨direct Reserve.eligibleUnassessedDepositOrdinaryOrder (fun x => payOut x 0 x.deposited)⟩
structure Unused where
  inOriginalOrder : List Applied
  requestedReturnRequiredHere : Nat
  interestRoundedByTrancheCents : Nat
  deriving Repr,ToJson,DecidableEq
def chronological : List Tranche → Bool
  | [] | [_] => true
  | a::b::xs => a.onDate.stamp ≤ b.onDate.stamp && chronological (b::xs)
def payReserve (q : Reserve) : Except String Unused := do
  if !q.eligibleUnassessedDepositOrdinaryOrder || !shortYears q.interestUntil ||
    !chronological q.deposited || q.usedForTax>originalAmount q.deposited ||
    !q.deposited.all (fun a => shortYears a.onDate && a.onDate.stamp ≤ q.interestUntil.stamp) then
    throw "Check §6603, disputable basis and 30-day letter, chronological allocation, refund endpoint and 2025–26 rates."
  let xs := payOut q 0 q.deposited
  return ⟨xs,mustGive q,(xs.map Applied.interestOnReturnedCents).sum⟩
def kept (jeopardy : Bool) : Reserve :=
  ⟨true,[⟨⟨2026,5,4⟩,10000,true⟩,⟨⟨2026,5,18⟩,3000,false⟩,⟨⟨2026,5,26⟩,6000,true⟩],
    9000,7000,jeopardy,⟨2026,6,29⟩⟩
end TaxLaw.Remedy
