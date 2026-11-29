import TaxLaw.NoInjunction
import TaxLaw.CreditBar
namespace TaxLaw.LiteralLaw
open Lean
open California (Date)
open Procedure (months)
-- Notice and extensions here relate to the particular denied
-- portion. Select one lawful trigger (or none). In particular a
-- later review does not restart the notice clock.
inductive NoticeTrigger where
  | writtenWaiverFiled (on : Date)
  | registeredOrCertifiedMailed (on : Date)
  | neither
  deriving Repr,ToJson,FromJson
def NoticeTrigger.start : NoticeTrigger → Option Date
  | .writtenWaiverFiled d | .registeredOrCertifiedMailed d => some d | .neither => none
structure TaxpayerTime where
  claimFiled : Date
  onDate : Date
  decisionByTimeOfSuit : Bool
  title11Section505Substitution : Bool
  trigger : NoticeTrigger
  writtenMutualExtensionThrough : Option Date
  reconsidered : Bool
  deriving Repr,ToJson,FromJson
def firstWait (x : TaxpayerTime) :=
  if x.title11Section505Substitution then California.Statute.plusDays 120 x.claimFiled
  else months x.claimFiled 6
def federalCutoff (x : TaxpayerTime) := x.trigger.start.map fun d =>
   Remedy.withConsent (months d 24) x.writtenMutualExtensionThrough
def taxTimeline (x : TaxpayerTime) :=
  x.claimFiled.valid && x.onDate.valid && x.claimFiled.stamp ≤ x.onDate.stamp &&
  x.trigger.start.all (fun d => d.valid && x.claimFiled.stamp ≤ d.stamp && d.stamp ≤ x.onDate.stamp) &&
  x.writtenMutualExtensionThrough.all (fun d =>
    d.valid && x.trigger.start.any (fun a => (months a 24).stamp ≤ d.stamp)) &&
  (match x.trigger with | .registeredOrCertifiedMailed _ => x.decisionByTimeOfSuit | _ => true)
def taxTime (x : TaxpayerTime) :=
  (x.decisionByTimeOfSuit || x.onDate.stamp > (firstWait x).stamp) &&
  (federalCutoff x).all (fun d => x.onDate.stamp ≤ d.stamp)
def TaxWindow (x : TaxpayerTime) :=
  (x.decisionByTimeOfSuit ∨ (firstWait x).stamp < x.onDate.stamp) ∧
  (∀ d ∈ federalCutoff x, x.onDate.stamp ≤ d.stamp)
theorem taxpayer_window (x : TaxpayerTime) : taxTime x ↔ TaxWindow x := by
  unfold taxTime TaxWindow; cases federalCutoff x <;> simp
theorem waiver_same_start (x : TaxpayerTime) (w : Date) :
    federalCutoff {x with trigger:=.writtenWaiverFiled w} =
    federalCutoff {x with trigger:=.registeredOrCertifiedMailed w} := rfl
theorem no_extra_time (x : TaxpayerTime) (a : Bool) :
    taxTime {x with reconsidered:=a} = taxTime x := rfl

structure ClaimWindow where
  waitThroughUnlessDecided : Date
  lastNominalDay : Option Date
  clearsSection6532a : Bool
  deriving Repr,DecidableEq,ToJson
def taxpayerWindow (x : TaxpayerTime) : Option ClaimWindow :=
  if taxTimeline x then some ⟨firstWait x,federalCutoff x,taxTime x⟩ else none
def USClaimTime (x : TaxpayerTime) (y : ClaimWindow) :=
  taxTimeline x ∧ y.waitThroughUnlessDecided = firstWait x ∧
  y.lastNominalDay = federalCutoff x ∧ (y.clearsSection6532a ↔ TaxWindow x)
theorem valid_claim_window (x : TaxpayerTime) (y : ClaimWindow) :
    taxpayerWindow x = some y ↔ USClaimTime x y := by
  unfold USClaimTime;rw [←taxpayer_window];cases y;unfold taxpayerWindow;split <;> grind
end TaxLaw.LiteralLaw
