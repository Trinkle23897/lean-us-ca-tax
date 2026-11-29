import TaxLaw.CreditBar
import TaxLaw.ReleaseClocks
namespace TaxLaw.Remedy
open SourceReading Procedure Merchants Lean
def graceEnd (d : Date) (demandDollars : Nat) (closed : List Date) :=
  if demandDollars ≥ 100000 then TraderRights.businessAfter d 10 closed
  else some (California.Statute.plusDays 21 d)
inductive DebtClass where
  | tax | ordinaryPenalty | addition6651a1Or6653OrPartII | estimate6654Or6655
  deriving Repr,ToJson,FromJson,DecidableEq
structure Arrear where
  debt : DebtClass
  dollars : Nat
  paymentDueBeforeExtension : Date
  returnDueWithExtensions : Date
  demand : Date
  demandedTotalDollars : Nat
  fullyPaid : Date
  closed : List Date
  standardSimpleChronologyNoWaiverOrCredit : Bool
  deriving Repr,ToJson,FromJson
structure Segment where
  origin : Date
  through : Date
  deriving Repr,ToJson,DecidableEq
def underPeriod (x : Arrear) (grace : Date) : Option Segment :=
  let within := decide (x.fullyPaid.stamp ≤ grace.stamp)
  let finish := if within then x.demand else x.fullyPaid
  match x.debt with
  | .ordinaryPenalty => if within then none else some ⟨x.demand,x.fullyPaid⟩
  | .estimate6654Or6655 => none
  | .addition6651a1Or6653OrPartII => some ⟨x.returnDueWithExtensions,finish⟩
  | .tax => some ⟨x.paymentDueBeforeExtension,finish⟩
def arrear : Article "US:6601" :=
  ⟨direct Arrear.standardSimpleChronologyNoWaiverOrCredit (fun x =>
    (graceEnd x.demand x.demandedTotalDollars x.closed).map (underPeriod x))⟩
def information : Article "US:6631" :=
  ⟨direct (fun noticeIndividualRequiredInterest : Bool => noticeIndividualRequiredInterest)
     (fun _ => "Specify imposing section and include computation with each notice")⟩
def specialInterest : Article "US:6612" :=
  ⟨references ["28 USC 2411(a)","6413(a)","2014(e), 6412, 6413(d), 6416, 6419, 6420, 6421"]⟩
theorem separate_charge (a : Arrear) (day : Date) :
     underPeriod {a with debt := .estimate6654Or6655} day = none := rfl
def duration (q : Segment) := civilDay q.through-civilDay q.origin
/-- For the range used here only Q2 2026 differs. Count the days after the
    start and through the finish. Only unrounded constant principal. -/
def secondDays (q : Segment) :=
  min (civilDay q.through) (civilDay ⟨2026,6,30⟩) -
    max (civilDay q.origin) (civilDay ⟨2026,3,31⟩)
def spans (deposit : Bool) (q : Segment) : List Reciprocal.Span :=
  let bp := if deposit then 400 else 700
  [⟨duration q-secondDays q,bp,false⟩,⟨secondDays q,bp-100,false⟩]
def accrued (deposit : Bool) (n : Nat) (q : Segment) := Reciprocal.interestCents (100*n) (spans deposit q)
theorem periods_add (d : Bool) (q : Segment) : ((spans d q).map Reciprocal.Span.days).sum = duration q := by
  simp only [duration,spans,secondDays,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega
def shortYears (d : Date) := d.valid && 2025 ≤ d.year && d.year ≤ 2026
structure Charge where
  payPromptlyThrough : Date
  period : Option Segment
  daysHere : Nat
  interestCents : Nat
  deriving Repr,ToJson,DecidableEq
def afterNotice (x : Arrear) : Except String Charge := do
  let some deadline := graceEnd x.demand x.demandedTotalDollars x.closed | throw "Unknown business calendar."
  if !x.standardSimpleChronologyNoWaiverOrCredit ||
    ![x.paymentDueBeforeExtension,x.returnDueWithExtensions,x.demand,x.fullyPaid].all shortYears ||
    !x.closed.all (·.valid) || x.dollars>x.demandedTotalDollars ||
    x.paymentDueBeforeExtension.stamp > x.demand.stamp || x.demand.stamp > x.fullyPaid.stamp ||
    (x.debt == .addition6651a1Or6653OrPartII && x.returnDueWithExtensions.stamp>x.demand.stamp) then
    throw "Use standard individual interest, no abatements, credits or special rates, and confirm period and calendar."
  let k := underPeriod x deadline
  return ⟨deadline,k,(k.map duration).getD 0,(k.map (accrued false x.dollars)).getD 0⟩
def demandNotice (amount : Nat) (kind : DebtClass) : Arrear :=
  ⟨kind,20000,date25,date25,⟨2026,4,27⟩,amount,⟨2026,5,12⟩,[],true⟩
end TaxLaw.Remedy
