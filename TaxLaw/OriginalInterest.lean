import TaxLaw.AccrualDays
namespace TaxLaw.Remedy
open SourceReading Procedure Merchants Lean
structure Issued where
  excess : Nat
  overpaidOn : Date
  originalProcessibleFiled : Date
  extendedDue : Date
  instrumentDate : Date
  agencyInterestEndpoint : Date
  foreignChapter3Or4 : Bool
  deriving Repr,ToJson,FromJson
def lag (us : Bool) (q : Issued) := if us && q.foreignChapter3Or4 then 180 else 45
def cutoff (us : Bool) (q : Issued) :=
  California.Statute.plusDays (lag us q) (laterDate q.originalProcessibleFiled date25)
def startAt (q : Issued) :=
  if q.originalProcessibleFiled.stamp > q.extendedDue.stamp then laterDate q.overpaidOn q.originalProcessibleFiled
  else q.overpaidOn
def refundDays (us : Bool) (q : Issued) : Option Segment :=
 if q.instrumentDate.stamp ≤ (cutoff us q).stamp || (startAt q).stamp ≥ q.agencyInterestEndpoint.stamp then none
 else some ⟨startAt q,q.agencyInterestEndpoint⟩
theorem prompt (us : Bool) (q : Issued) (timely : q.instrumentDate.stamp ≤ (cutoff us q).stamp) :
    refundDays us q = none := by simp [refundDays,timely]
theorem late_origin (us : Bool) (q : Issued) (late : q.originalProcessibleFiled.stamp > q.extendedDue.stamp)
    (period : Segment) (posted : refundDays us q = some period) :
    q.originalProcessibleFiled.stamp ≤ period.origin.stamp := by
  unfold refundDays at posted
  split at posted
  · contradiction
  cases posted
  simp only [startAt,late, ↓reduceIte,laterDate]
  split <;> omega
def refundInterest : Article "US:6611" := ⟨onFacts (refundDays true)⟩
structure TwoInterest where
  federal : Issued
  california : Issued
  originalIndividual25OnlyNoSpecialAdjustment : Bool
  deriving Repr,ToJson,FromJson
def validIssue (q : Issued) :=
  [q.overpaidOn,q.originalProcessibleFiled,q.extendedDue,q.instrumentDate,q.agencyInterestEndpoint].all
    (fun d => d.valid && d.year==2026) &&
  q.extendedDue.stamp ≥ date25.stamp &&
   q.originalProcessibleFiled.stamp ≤ q.instrumentDate.stamp &&
   q.overpaidOn.stamp ≤ q.instrumentDate.stamp && q.agencyInterestEndpoint.stamp ≤ q.instrumentDate.stamp &&
   civilDay q.instrumentDate-civilDay q.agencyInterestEndpoint ≤ 30
structure Yield where
  noInterestIfPaidBy : Date
  daysBearing : Nat
  calculatedCents : Nat
  deriving Repr,ToJson,DecidableEq
def payoff (us : Bool) (r : Issued) : Yield :=
  match refundDays us r with
  | none => ⟨cutoff us r,0,0⟩
  | some d =>
    let state := Reciprocal.Span.mk (duration d) (Reciprocal.rateCA d.origin.stamp false) false
    let amount := if us then accrued false r.excess d else Reciprocal.interestCents (100*r.excess) [state]
    ⟨cutoff us r,duration d,amount⟩
structure BothYield where
  federal : Yield
  state : Yield
  deriving Repr,ToJson,DecidableEq
def interestCheck (q : TwoInterest) : Except String BothYield := do
  if !q.originalIndividual25OnlyNoSpecialAdjustment || !validIssue q.federal || !validIssue q.california ||
    q.california.foreignChapter3Or4 then throw "Confirm ordinary original refunds, return processibility, official end dates, and individual rates."
  return ⟨payoff true q.federal,payoff false q.california⟩
def paired (d : Nat) (foreign : Bool) : TwoInterest :=
  let r : Issued := ⟨2400,date25,⟨2026,4,20⟩,⟨2026,10,15⟩,⟨2026,6,d⟩,⟨2026,6,2⟩,false⟩
  ⟨{r with foreignChapter3Or4 := foreign},r,true⟩
end TaxLaw.Remedy
