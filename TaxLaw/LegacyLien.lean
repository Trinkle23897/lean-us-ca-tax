import TaxLaw.LegacyRefund
namespace TaxLaw.Legacy
open Lean SourceReading Succession
open California (Date)

inductive ProbateUse where | unchanged | transferred | chargedOrLeased
  deriving Repr, ToJson, FromJson
inductive Secured where | none | ordinary | proceeds | subordinatePlusProceeds
  deriving Repr, ToJson, DecidableEq
structure Enforcement where
  due : Date
  firstUnpaidDelinquent : Date
  deficiency : Option Date
  delinquency : Option Date
  noticeTimely7171AndStillLive : Bool
  lastFiled7171 : Option Date
  unpaidNow : Bool
  dischargedLien : Bool
  commencedWithinFiveYears : Bool
  protectedGoodFaithAcquirer : Bool
  action : Date
  probate : ProbateUse
  competentCourt : Bool
  liablePersonOrPropertySubjectToLien : Bool
  judgment : Bool
  deriving Repr, ToJson, FromJson
def notPastTen (a : Date) (issued : Option Date) :=
  issued.all (fun d => a.stamp ≤ (later d 120).stamp)
def contestable (gst : Bool) (v : Enforcement) :=
  v.unpaidNow && v.action.stamp > v.due.stamp &&
   notPastTen v.action (if gst then v.deficiency else v.delinquency)
def enforce (q : Enforcement) :=
  q.competentCourt && q.liablePersonOrPropertySubjectToLien
def civilCase (gst : Bool) := direct (fun q => contestable gst q && enforce q)
  (fun _ => "state may enforce tax or lien through civil action")
def enforceEstate : Article "CA:13601" := ⟨civilCase false⟩
def enforceSkip : Article "CA:16800" := ⟨civilCase true⟩
def collectionLimit : Article "CA:13680" := ⟨direct (fun _ => true) (contestable false)⟩
def skipLimit : Article "CA:16830" := ⟨direct (fun _ => true) (contestable true)⟩

-- State tax lien as to this party. Release by transfer can
-- attach the lien to proceeds even after the original asset is sold.
def burden (gst : Bool) (e : Enforcement) :=
  let disappeared := e.dischargedLien || !e.unpaidNow || e.action.stamp < e.due.stamp ||
    (!notPastTen e.action e.deficiency && (gst || !e.noticeTimely7171AndStillLive)) ||
    (!e.commencedWithinFiveYears && e.protectedGoodFaithAcquirer && (later e.due 60).stamp < e.action.stamp)
  if disappeared then Secured.none else
    match e.probate with
    | .unchanged => .ordinary
    | .transferred => .proceeds
    | .chargedOrLeased => .subordinatePlusProceeds
def encumbrance : Article "CA:13610" := ⟨direct (fun _ => true) (burden false)⟩
def skippedProperty : Article "CA:16810" := ⟨direct (fun _ => true) (burden true)⟩
theorem payment_clears (x : Enforcement) (h : x.unpaidNow = false) (skip : Bool) :
    burden skip x = .none ∧ contestable skip x = false := by simp [burden,contestable,h]

def issueWarrant (x : Enforcement) :=
  x.unpaidNow && x.action.stamp ≥ x.firstUnpaidDelinquent.stamp &&
   (notPastTen x.action (some x.firstUnpaidDelinquent) ||
    x.lastFiled7171.any (fun d => d.stamp ≤ x.action.stamp && notPastTen x.action (some d)))
def lienWarrant : Article "CA:13615" :=
  ⟨direct issueWarrant (fun _ => "warrant of Controller or representative to sheriff or marshal, effect of writ")⟩
def charges : Article "CA:13617" :=
  ⟨direct (fun v : Bool × Nat × Nat × Nat => v.1) (fun (_,fees,commissions,expenses) => fees+commissions+expenses)⟩
def executable (x : Enforcement) :=
  x.judgment && x.unpaidNow && x.firstUnpaidDelinquent.stamp ≤ x.action.stamp
def byWrit : Article "CA:13620" := ⟨direct executable (fun _ => "Controller may obtain execution")⟩
def bySkipWrit : Article "CA:16820" := ⟨byWrit.rule⟩
def assetsReached : Article "CA:13621" :=
  ⟨direct (fun v : Bool × Bool × Bool => v.1) (fun (_,ofLiableParty,subjectToLien) => ofLiableParty || subjectToLien)⟩
def transferReached : Article "CA:16821" := ⟨assetsReached.rule⟩
def freeWrit : Article "CA:13622" := ⟨direct executable (fun _ => ("Controller fee",0))⟩
def initialProof : Article "CA:13681" :=
  ⟨direct (fun q : Bool × Nat => q.1) (fun (_,n) => ("prima facie imposition, due and statutory compliance",n))⟩
def injunction : Article "CA:13682" :=
  ⟨direct (fun z : Bool × Bool => z.1 && z.2) (fun _ => "process to prevent collection barred")⟩
def interstateSuit : Article "CA:13683" :=
  ⟨direct (fun _ : Bool × Bool × Bool => true) (fun (stateGoingOut,otherReciprocal,certified) =>
    (stateGoingOut || otherReciprocal,!stateGoingOut && certified))⟩
def cumulative : Article "CA:13684" :=
  ⟨direct (fun z : Bool × List Nat => z.1) (fun (_,otherAvailableRemedies) => otherAvailableRemedies)⟩
end TaxLaw.Legacy
