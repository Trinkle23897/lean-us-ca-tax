import TaxLaw.IncomeLimitationConsents
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

-- Intervals carry the first and last affected civil days, inclusive.
-- None marks an unresolved proceeding. Half-open spans are used
-- internally so overlapping bankruptcy and subpoena stays count once.
structure PendingPeriod where
  first : Date
  last : Option Date
  deriving Repr, ToJson, FromJson
def validPendingPeriod (x : PendingPeriod) :=
  x.first.valid && x.last.all (fun d => d.valid && x.first.stamp ≤ d.stamp)
def proceedingPending (x : PendingPeriod) (day : Date) :=
  x.first.stamp ≤ day.stamp && x.last.all (fun d => day.stamp ≤ d.stamp)
structure StopInterval where
  first : Nat
  afterLast : Nat
  unresolved : Bool
  deriving Repr, DecidableEq
def suspensionUntil (x : PendingPeriod) (tailDays : Nat) (asOf : Date) : Option StopInterval :=
  let closed := x.last.filter (fun d => d.stamp ≤ asOf.stamp)
  if x.first.stamp > asOf.stamp then none else
    some ⟨civilDay x.first,civilDay (closed.getD asOf)+1+tailDays,closed.isNone⟩
def insertSuspension (x : StopInterval) : List StopInterval → List StopInterval
  | [] => [x]
  | h::xs => if x.first ≤ h.first then x::h::xs else h :: insertSuspension x xs
structure SuspensionTotal where
  next : Nat
  last : Nat
  unresolved : Bool
  deriving Repr, DecidableEq
def addSuspension (s : SuspensionTotal) (x : StopInterval) : SuspensionTotal :=
  let first := max s.next x.first
  if first > s.last || first ≥ x.afterLast then
    {s with unresolved := s.unresolved || (x.unresolved && x.first ≤ s.last)}
  else ⟨x.afterLast,s.last + (x.afterLast-first),s.unresolved || x.unresolved⟩
def runSuspensions (firstClockDay lastDay : Nat) (periods : List StopInterval) :=
  let ordered := periods.foldr insertSuspension []
  ordered.foldl addSuspension ⟨firstClockDay,lastDay,false⟩
theorem ended_clock_is_not_revived (s : SuspensionTotal) (x : StopInterval)
    (late : s.last < x.first) : addSuspension s x = s := by
  have m : s.last < max s.next x.first := by omega
  simp [addSuspension,m,Nat.not_le.mpr late]
theorem intersecting_stops_once :
    (runSuspensions 10 25 [⟨30,34,false⟩,⟨13,22,false⟩,⟨4,15,false⟩]).last = 41 ∧
    (runSuspensions 10 25 [⟨13,22,false⟩,⟨13,22,false⟩,⟨35,42,false⟩]).last = 34 :=
  by decide +kernel
def periodVerdict (start due : Date) (stops : List StopInterval) :=
  runSuspensions (civilDay start+1) (civilDay due) stops
def stayedLimit (start due : Date) (stops : List StopInterval) :=
  let v := periodVerdict start due stops
  if v.unresolved then Remedy.Expiry.awaitsInformation
  else Remedy.Expiry.finite (plusDays (v.last - civilDay due) due)
def limitEffect : Option Remedy.Expiry → Effect
  | none => .review "Identify the applicable statutory period and verify all dates."
  | some .noGeneralLimit => .instruction "No fixed time limit for this ground of assessment."
  | some .awaitsInformation => .instruction "Period remains open pending information or the end of a suspension."
  | some (.finite d) => .deadline d

inductive QuashActor where
  | liablePerson | agent | nominee | underDirectionOrControl | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure TaxSubpoena where
  served : Date
  concernsThisPerson : Bool
  issuedUnder19504 : Bool
  motion7465To7476 : Option (QuashActor × Date)
  enforcementAndAppeals : List PendingPeriod
  finalResolutionOfResponse : Option Date
  deriving Repr, ToJson, FromJson
def subpoenaActive (x : TaxSubpoena) (asOf : Date) :=
  x.concernsThisPerson && x.served.valid && x.served.stamp > 19991010 && x.served.stamp ≤ asOf.stamp
def ownMotion (x : TaxSubpoena) (asOf : Date) :=
  x.motion7465To7476.any fun (actor,made) => actor != .other && made.stamp ≤ asOf.stamp
def validSubpoena (x : TaxSubpoena) :=
  x.served.valid && x.motion7465To7476.all (fun (_,d) => d.valid && x.served.stamp ≤ d.stamp) &&
    x.enforcementAndAppeals.all (fun p => validPendingPeriod p && x.served.stamp ≤ p.first.stamp) &&
    x.finalResolutionOfResponse.all (fun d => d.valid && x.served.stamp ≤ d.stamp)
def subpoenaIntervals (x : TaxSubpoena) (asOf : Date) : List StopInterval :=
  if !subpoenaActive x asOf || !validSubpoena x then []
  else if ownMotion x asOf then
    x.enforcementAndAppeals.filterMap (fun p => suspensionUntil p 0 asOf)
  else
    let begins := Procedure.months x.served 6
    let period := PendingPeriod.mk begins x.finalResolutionOfResponse
    if x.issuedUnder19504 && validPendingPeriod period
    then (suspensionUntil period 0 asOf).toList else []
structure SubpoenaClock where
  provision : Nat
  asOf : Date
  subpoena : TaxSubpoena
  startsAfter : Date
  priorLastDay : Option Date
  deriving Repr, ToJson, FromJson
def subpoenaPeriodRows (key : String) (c : SubpoenaClock) : Plan Effect :=
  let x := c.subpoena
  let covered := c.asOf.valid && subpoenaActive x c.asOf && [19057,19087,19704].contains c.provision
  let valid := validSubpoena x && c.startsAfter.valid &&
    c.priorLastDay.all (fun d => d.valid && c.startsAfter.stamp ≤ d.stamp)
  let own := ownMotion x c.asOf
  let stays := subpoenaIntervals x c.asOf
  let row (b : Bool) (rule : String) :=
    let effective := covered && b && !stays.isEmpty
    let through := c.priorLastDay.map (fun d => stayedLimit c.startsAfter d stays)
    [clause effective False (Effect.instruction rule),
     clause (effective && valid && through.isSome) False (limitEffect through),
     clause (covered && b && !valid) False (.review "Check subpoena chronology, judicial proceedings and original period.")]
  ⟨key,[
    row own "Suspend during pending enforcement proceedings and appeals on a qualifying motion to quash.",
    row (!own && x.issuedUnder19504)
      "Suspend while the §19504 response remains unresolved starting six months after service." ++
      [clause (covered && !own && x.issuedUnder19504 && !stays.isEmpty) False
        (.deadline (Procedure.months x.served 6))],
    directRow (x.served.valid && x.served.stamp > 19991010)
      "The amendment applies to subpoenas served after October 10, 1999."]⟩
def subpoenaExample : SubpoenaClock :=
  ⟨19057,⟨2025,7,7⟩,⟨⟨2025,1,6⟩,true,true,none,[],some ⟨2025,7,7⟩⟩,
    ⟨2022,4,15⟩,some ⟨2026,4,15⟩⟩
theorem unresolved_response_boundary :
    let q := subpoenaExample
    subpoenaIntervals q.subpoena ⟨2025,7,5⟩ = [] ∧
    claimAt (decidePlan (subpoenaPeriodRows "19064" q)) 1 1 =
      some (.enacted (.deadline ⟨2026,4,17⟩)) ∧
    ¬subpoenaActive {q.subpoena with served := ⟨1999,10,10⟩} q.asOf := by decide +kernel
end TaxLaw.StateProcedureLaw
