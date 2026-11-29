import TaxLaw.WorkerClass
namespace TaxLaw.Payroll
open Lean SourceReading TaxCode.Individual

-- Average account benefits ratio in tenths after rounding UP.
-- (representative / employer basis points, employee basis points)
def secondTier (tenths : Nat) : Nat × Nat :=
  if tenths < 25 then (2210,490) else if tenths < 30 then (1810,490)
  else if tenths < 35 then (1510,490) else if tenths < 40 then (1410,490)
  else if tenths < 61 then (1310,490) else if tenths < 65 then (1260,440)
  else if tenths < 70 then (1210,390) else if tenths < 75 then (1160,340)
  else if tenths < 80 then (1110,290) else if tenths < 85 then (1010,190)
  else if tenths < 90 then (910,90) else (820,0)
def averaged (numerator denominator : Nat) :=
  secondTier ((10*numerator+denominator-1)/denominator)
def postedRate : Article "US:3241" :=
  ⟨direct (fun x : Nat × Nat => x.2 > 0)
    (fun x => (averaged x.1 x.2,"publish by December 1 for following year"))⟩
theorem rounded_up :
    averaged 600 100 = (1310,490) ∧ averaged 601 100 = (1260,440) ∧
    averaged 899 100 = (820,0) := by decide +kernel

structure RailBase where
  firstTier : Nat
  secondTier : Nat
  hi : Nat
  deriving DecidableEq, Repr, ToJson
def railBase (p : Continuity) : RailBase :=
  ⟨subjectBase 176100 p,subjectBase 130800 p,p.current⟩
def compensation : Article "US:3231" :=
  ⟨direct (fun _ : Continuity => true) railBase⟩
def representativeBase : Article "US:3212" :=
  ⟨direct (fun q : Bool × Continuity => q.1) (fun q => railBase q.2)⟩
def firstRate (p : RailBase) := tax p.firstTier 620+tax p.hi 145
def employerRail (p : RailBase) := firstRate p + tax p.secondTier 1310
def employerTicket : Article "US:3221" :=
  ⟨direct (fun _ : Continuity => true) (fun u => employerRail (railBase u))⟩
def retainedRail (p : Continuity) :=
  firstRate (railBase p)+tax (railBase p).secondTier 490+collectAdditional (prior p) p.current
def deductTicket : Article "US:3202" :=
  ⟨direct (fun _ : Continuity => true) retainedRail⟩
structure Journey where
  filing : Filing
  annualCoveredRail : Nat
  regularHIAndPositiveSE : Nat
  employeeRepresentative : Bool
  ordinaryOneRailPayerAllOtherSourcesOnlyForSurtax : Bool
  deriving Repr, ToJson, FromJson
structure Tracks where
  wages : RailBase
  ordinaryRailTierOneCents : Nat
  secondTierEmployeeOrRepCents : Nat
  extraRRTACents : Nat
  otherSurtaxCents : Nat
  employeeTaxOnRailCents : Nat
  employerLiabilityCents : Nat
  employerWithholdsCents : Nat
  deriving Repr, ToJson
def charges (v : Journey) : Tracks :=
  let rep := v.employeeRepresentative
  let period := Continuity.mk false false 0 0 v.annualCoveredRail
  let r := railBase period
  let first := if rep then tax r.firstTier 1240 + tax r.hi 290 else firstRate r
  let second := tax r.secondTier (if rep then 1310 else 490)
  let extra := excess v.filing r.hi
  ⟨r,first,second,extra,excess v.filing v.regularHIAndPositiveSE,first+second+extra,
    if rep then 0 else employerRail r,if rep then 0 else retainedRail period⟩
def workerTicket : Article "US:3201" :=
  ⟨direct (fun x : Journey => !x.employeeRepresentative &&
      x.ordinaryOneRailPayerAllOtherSourcesOnlyForSurtax) (fun x => (charges x).employeeTaxOnRailCents)⟩
def representativeTicket : Article "US:3211" :=
  ⟨direct (fun x : Journey => x.employeeRepresentative &&
      x.ordinaryOneRailPayerAllOtherSourcesOnlyForSurtax) (fun x => (charges x).employeeTaxOnRailCents)⟩
def tickets (x : Journey) : Except String Tracks :=
  if x.ordinaryOneRailPayerAllOtherSourcesOnlyForSurtax then .ok (charges x)
  else .error "One annual ordinary RRTA base, no spouse RRTA wages or mixed representative status. Figure excess retirement withholding separately."
def ride (comp other : Nat) (rep := false) : Journey := ⟨.single,comp,other,rep,true⟩
theorem both_kinds_separate (x : Journey) (normal : Nat) :
    (charges {x with regularHIAndPositiveSE := normal}).employeeTaxOnRailCents =
      (charges x).employeeTaxOnRailCents := rfl

-- Never add the historical 4% without the transfer-account predicate.
structure RailDebt where
  railEmployerOrRep : Bool
  paidSubject8aMonthly : Nat
  principalOfPreOct1985TransferFirstOfMonth : Nat
  interestRemainingFirstOfMonth : Nat
  previouslyTerminated : Bool
def collectDebt (q : RailDebt) :=
  q.railEmployerOrRep && !q.previouslyTerminated &&
    (q.principalOfPreOct1985TransferFirstOfMonth > 0 || q.interestRemainingFirstOfMonth > 0)
def debt : Article "US:3321" := ⟨direct collectDebt (fun x => 4*x.paidSubject8aMonthly)⟩
def railWages : Article "US:3322" :=
  ⟨direct RailDebt.railEmployerOrRep (fun x => x.paidSubject8aMonthly)⟩
def compel : Article "US:3232" :=
  ⟨direct (fun (x : Bool × Bool × Bool) => x.1 && (x.2.1 || x.2.2))
     (fun _ => "district court may compel compliance on Attorney General application")⟩
def reverseCredit (wrong right : Nat) := (min wrong right,wrong-right)
def wrongChapter : Article "US:3503" :=
  ⟨direct (fun x : Bool × Nat × Nat => x.1) (fun q => reverseCredit q.2.1 q.2.2)⟩
theorem refunded_or_credited (wrong right : Nat) :
    (reverseCredit wrong right).1+(reverseCredit wrong right).2 = wrong := by
  unfold reverseCredit; omega
end TaxLaw.Payroll
