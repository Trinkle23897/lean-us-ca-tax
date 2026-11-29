import TaxLaw.LegacyDebt
namespace TaxLaw.Legacy
open Lean SourceReading Succession
open California (Date)

structure ClaimDate where
  dueReturn : Date
  paid : Date
  overpaid : Date
  federalFinal : Date
  application : Option Date
  determination : Option Date
  warrant : Option Date
  daySuit : Option Date
  erroneousCents : Nat
  controllerFoundAndProof : Bool
  partyPaid : Bool
  deriving Repr, ToJson, FromJson
def refundLimit (gst : Bool) (z : ClaimDate) :=
  if gst then laterDate (later z.dueReturn 48) (later z.overpaid 12)
  else later z.federalFinal 12
def within (taking : Option Date) (due : Date) := taking.any (fun a => a.stamp ≤ due.stamp)
def timelyRefund (gst : Bool) (q : ClaimDate) :=
  within q.application (refundLimit gst q) || (gst && within q.warrant (refundLimit gst q))
def giveBack (gst : Bool) (q : ClaimDate) :=
  if q.partyPaid && q.controllerFoundAndProof && timelyRefund gst q then q.erroneousCents else 0
def estateRefund : Article "CA:13560" := ⟨direct (fun _ => true) (giveBack false)⟩
def skipRefund : Article "CA:16850" := ⟨direct (fun _ => true) (giveBack true)⟩
def withinYear : Article "CA:13561" := ⟨direct (fun _ => true) (refundLimit false)⟩
def warrantRefund : Article "CA:13562" :=
  ⟨direct (fun q => giveBack false q > 0)
    (fun q => ("Controller draws warrant on Treasurer in favor of payor",giveBack false q))⟩
def errorTime : Article "CA:16851" :=
  ⟨direct (fun _ : ClaimDate => true)
    (fun q => (refundLimit true q,timelyRefund true q,q.application.isSome))⟩

inductive Standing where | payor | heir | executor | administrator | assignee
  deriving DecidableEq
def afterJudgment : Article "CA:16852" :=
  ⟨direct (fun t : Standing × Date × Nat => t.1 != .assignee && t.2.2 > 0)
    (fun (_,final,excess) => (later final 12,excess))⟩
def suitLimit (v : ClaimDate) :=
  let base := laterDate (later v.dueReturn 48) (later v.paid 12)
  laterDate base ((v.determination.map (fun a => plusDays a 90)).getD base)
def timelySuit (u : ClaimDate) := u.partyPaid && within u.daySuit (suitLimit u)
def reviewRefund : Article "CA:16860" :=
  ⟨direct ClaimDate.partyPaid (fun x => (suitLimit x,timelySuit x))⟩
def process : Article "CA:16861" := ⟨direct timelySuit (fun _ => "serve state via Controller")⟩
def decision : Article "CA:16862" :=
  ⟨direct (fun x : ClaimDate × Bool => timelySuit x.1 && x.2)
    (fun _ => "Controller represents state, court reviews and confirms or modifies by judgment")⟩

-- Civil schedule for simple interest. One interval of fixed rate.
-- Controller determines closing day within 30 days preceding warrant.
def auction (p : Date) :=
  if p.month ≤ 6 then (p.year-1,7) else (p.year,1)
def refundRate (v : Date) (treasuryBP : Nat) :=
  if v.stamp < 20020701 then none else some (auction v,min 500 treasuryBP)
def simpleInterest (penaltyDay paid : Date) (principalCents days divisorDays rateBP : Nat) :=
  (laterDate penaltyDay paid,DRD.ratio (days*min 500 rateBP) (10000*divisorDays) principalCents)
def twoRegimes : Article "CA:13563" :=
  ⟨direct (fun v : Date × Nat => v.1.valid) (fun (p,bp) =>
     (refundRate p bp,if p.stamp < 20020701 then "6621(a)(1) and 6622" else "simple, up to 5%"))⟩
def overGST : Article "CA:16870" := ⟨daily⟩ -- use overpayment spans
theorem state_rates :
    refundRate ⟨2002,6,30⟩ 720 = none ∧ refundRate ⟨2002,7,1⟩ 720 = some ((2002,1),500) ∧
    refundRate ⟨2003,1,1⟩ 400 = some ((2002,7),400) := by decide +kernel
end TaxLaw.Legacy
