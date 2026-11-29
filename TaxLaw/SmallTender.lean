import TaxLaw.AssessmentPriorities
namespace TaxLaw.Preparers
open SourceReading Procedure Merchants Lean
inductive Role where
  | preparer | promoter | assisting | frivolous
  deriving Repr,ToJson,FromJson,DecidableEq
structure Dispute where
  role : Role
  asOf : Date
  assessmentDemand : Date
  penalty : Nat
  paidDollars : Nat
  paid : Date
  claimed : Date
  denied : Option Date
  properSuit : Option Date
  finalResolution : Bool
  deriving Repr,ToJson,FromJson
def thirtyAfter := California.Statute.plusDays 30
def startStay (q : Dispute) :=
  q.role != .frivolous && q.penalty > 0 && 100*q.paidDollars ≥ 15*q.penalty &&
    q.paid.stamp ≥ q.assessmentDemand.stamp && q.claimed.stamp ≥ q.paid.stamp &&
    q.claimed.stamp ≤ (thirtyAfter q.assessmentDemand).stamp && q.claimed.stamp ≤ q.asOf.stamp
def lastSuit (q : Dispute) :=
  let six := months q.claimed 6
  let denial := q.denied.getD six
  thirtyAfter (if denial.stamp < six.stamp then denial else six)
def enacted (q : Dispute) :=
  let deadline := lastSuit q
  startStay q && !q.finalResolution &&
    (q.asOf.stamp ≤ deadline.stamp || q.properSuit.any (fun d => d.stamp ≤ deadline.stamp && d.stamp ≤ q.asOf.stamp))
theorem low_tender (q : Dispute) (small : 100*q.paidDollars < 15*q.penalty) :
    enacted q = false := by simp [enacted,startStay,Nat.not_le.mpr small]
theorem excluded_filing (q : Dispute) (f : q.role = .frivolous) :
    enacted q = false := by simp [enacted,startStay,f]
structure Tentative where
  authorityHasBurdenUnder6703Or19180 : Bool
  deadlineForSuitToPreserveStay : Option Date
  protectionHere : Bool
  court : String
  deriving Repr,ToJson,DecidableEq
def terms (us : Bool) (a : Dispute) : Tentative :=
  ⟨a.role != .preparer,if startStay a then some (lastSuit a) else none,
   enacted a,if us then "United States district court" else "Superior court"⟩
def dueUS : Article "US:6703" := ⟨direct (fun q : Dispute => q.role != .preparer) (terms true)⟩
def dueCA : Article "CA:19180" := ⟨direct (fun q : Dispute => q.role != .preparer) (terms false)⟩
structure TwoVenues where
  us : Tentative
  state : Tentative
  deriving Repr,ToJson,DecidableEq
def dispute (x : Dispute) : Except String TwoVenues := do
  let dates := [x.assessmentDemand,x.paid,x.claimed,x.asOf] ++ x.denied.toList ++ x.properSuit.toList
  if !dates.all (fun d => d.valid && d.stamp ≤ x.asOf.stamp) || x.paidDollars>x.penalty ||
     (x.denied.toList++x.properSuit.toList).any (fun d => d.stamp<x.claimed.stamp) then
    throw "Need unadjusted effective dates and no other stays. Confirm tribunal and timely filed claim."
  return ⟨terms true x,terms false x⟩
def deposit (amount : Nat) (suit : Bool) : Dispute :=
  ⟨.assisting,⟨2026,9,11⟩,⟨2026,5,11⟩,10000,amount,⟨2026,6,10⟩,⟨2026,6,10⟩,some ⟨2026,8,11⟩,
     if suit then some ⟨2026,9,10⟩ else none,false⟩
end TaxLaw.Preparers
