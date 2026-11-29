import TaxLaw.TwoPetitions
namespace TaxLaw.ExciseAssessment
open SourceReading Procedure Merchants Lean
inductive Tender where
 | person (day : Date) (minute : Nat)
 | cancellationOn (day : Date)
 | none
 deriving ToJson,FromJson,Repr
def beforeClose (due : Date) : Tender → Bool
 | .person d m => d.stamp < due.stamp || (d.stamp == due.stamp && m < 1020)
 | .cancellationOn d => d.stamp ≤ due.stamp
 | .none => false
theorem at_five_late (due : Date) : beforeClose due (.person due 1020) = false := by simp [beforeClose]
theorem mail_at_close (due : Date) : beforeClose due (.cancellationOn due) := by simp [beforeClose]
structure Weekly where
 saturday : Date
 weekLastTransaction : Date
 returnMade : Bool
 installment : Nat
 fullPayment : Tender
 deriving Repr,FromJson,ToJson
structure Consequences where
 tuesday : Date
 additionalAfter : Date
 mayRevokeAndAccelerate : Bool
 weeklyFive : Nat
 anotherTen : Nat
 monthlyReturnRequired : Bool
 deriving Repr,DecidableEq,ToJson
def week (x : Weekly) : Consequences :=
 let t := California.Statute.plusDays 3 x.saturday
 let m := monthEndAfter x.weekLastTransaction 1
 let late := !beforeClose t x.fullPayment && x.installment>0
 ⟨t,m,!x.returnMade || late,
    if x.returnMade && late then (x.installment+10)/20 else 0,
    if !beforeClose m x.fullPayment then penaltyTen x.installment else 0,true⟩
theorem first_not_in_second (x : Weekly) (r : Bool) :
 (week {x with returnMade := r}).anotherTen = (week x).anotherTen := by rfl
def install (x : Weekly) : Except String Consequences := do
 let good := match x.fullPayment with
 | .person d m => d.valid && m < 1440
 | .cancellationOn d => d.valid
 | .none => true
 if !x.saturday.valid2025 || civilDay x.saturday % 7 != 5 ||
    !x.weekLastTransaction.valid2025 || x.weekLastTransaction.stamp>x.saturday.stamp ||
    civilDay x.weekLastTransaction + 6 < civilDay x.saturday || !good then
   throw "Confirm Saturday, last taxable event, local time and unshifted due dates. No partial payments."
 return week x
def oneWeek (minutes : Nat) : Weekly :=
 ⟨⟨2025,3,15⟩,⟨2025,3,14⟩,true,100000,
    if minutes == 0 then .none else .person ⟨2025,3,18⟩ minutes⟩
def failureCombined (paidLate returnLate : Bool) (subject netOfPrepayments : Nat) :=
 min (penaltyTen netOfPrepayments)
   ((if paidLate then penaltyTen subject else 0)+(if returnLate then penaltyTen netOfPrepayments else 0))
theorem maximum_per_return (l r : Bool) (sub net : Nat) :
 failureCombined l r sub net ≤ penaltyTen net := Nat.min_le_left _ _
def applyPayment (paid : Nat) (a : ExciseSecurity.Amounts) :=
 let rest := paid-a.interest
 let principal := rest-a.penalty
 (min paid a.interest,min rest a.penalty,min principal a.tax,principal-a.tax)
theorem residual (paid : Nat) (a : ExciseSecurity.Amounts) :
 let p := applyPayment paid a
 p.1+p.2.1+p.2.2.1+p.2.2.2=paid := by simp only [applyPayment]; omega
def tuesday_60334 : Article "CA:60334" :=
  ⟨onFacts (fun q : Bool × Date × Nat =>
    let (required,saturday,tax) := q
    if required then some (California.Statute.plusDays 3 saturday,tax) else none)⟩
def tuesday_7701 : Article "CA:7701" :=
  ⟨tuesday_60334.rule⟩
def retainMonthly_60335 : Article "CA:60335" :=
  ⟨direct (fun weekly : Bool => weekly) (fun _ => "Monthly verified return still required")⟩
def retainMonthly_7702 : Article "CA:7702" :=
  ⟨retainMonthly_60335.rule⟩
def revoke_60336 : Article "CA:60336" :=
  ⟨onFacts (fun x : Weekly => (week x).mayRevokeAndAccelerate)⟩
def revoke_7703 : Article "CA:7703" :=
  ⟨revoke_60336.rule⟩
def full_60337 : Article "CA:60337" :=
  ⟨onFacts (fun x : Weekly => if (week x).mayRevokeAndAccelerate then some (x.installment,"Jeopardy determination and forthwith collection") else none)⟩
def full_7704 : Article "CA:7704" :=
  ⟨full_60337.rule⟩
def weekly_60338 : Article "CA:60338" :=
  ⟨onFacts install⟩
def weekly_7705 : Article "CA:7705" :=
  ⟨onFacts install⟩
def jeopardyAPR_60339 : Article "CA:60339" :=
  ⟨interest_60314.rule⟩
def jeopardyAPR_7706 : Article "CA:7706" :=
  ⟨interest_60314.rule⟩
def delinquent_7658_5 : Article "CA:7658.5" :=
  ⟨onFacts (fun q : Nat × ExciseSecurity.Amounts =>
    let (payment,a) := q
    applyPayment payment a)⟩
def treasury_7715 : Article "CA:7715" :=
  ⟨onFacts (fun collected : List Nat => (collected.sum,"Deposit and advise Controller"))⟩
def inform_7716 : Article "CA:7716" :=
  ⟨onFacts (fun q : List Nat × List Nat =>
    let (determined,selfDetermined) := q
    (determined ++ selfDetermined,"Notify Controller for record"))⟩
end TaxLaw.ExciseAssessment
