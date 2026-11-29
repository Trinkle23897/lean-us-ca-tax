import TaxLaw.Imported
namespace TaxLaw.Permits
open California SourceReading Lean

structure Application where
  distinctPlaces : Nat
  prescribedAuthenticatedIdentifyingActiveApplication : Bool
  security6701 : Bool
  informedOf6072And6094_5 : Bool
  formerRevocation : Bool
  agencySatisfiedWithFutureCompliance : Bool
  validDiscretionaryRefusal : Bool

def issue (a : Application) :=
  if a.prescribedAuthenticatedIdentifyingActiveApplication && a.security6701 &&
     a.informedOf6072And6094_5 && (!a.formerRevocation || a.agencySatisfiedWithFutureCompliance) &&
     !a.validDiscretionaryRefusal then a.distinctPlaces else 0

def applying : Article "CA:6066" := ⟨direct (fun _ : Application => true)
  (fun a => (a.distinctPlaces,"Seller's active business statement, prescribed authentication, name, sites and required details. Approved electronic media permitted."))⟩
def localProcess : Article "CA:6066.3" := ⟨direct (fun _ : Date × Bool => true)
  (fun p => (Statute.plusDays (if p.2 then 120 else 30) p.1,
    "If local government collects data, transmit it as preliminary application and §§6066.3/7209 notice. Copy determination and receipt back. Standardize after consultation. No applicant fee."))⟩
def localNumber : Article "CA:6066.4" := ⟨direct (fun hasNumber : Bool => hasNumber)
  (fun _ => "Local authority may require existing account number.")⟩
def warned : Article "CA:6066.5" := ⟨direct (fun formProvided : Bool => formProvided)
  (fun _ => "Provide prescribed written notice of §§6072 and 6094.5 including penalties with form.")⟩
def issuance : Article "CA:6067" := ⟨direct (fun _ => true)
  (fun p => (issue p,"Nonassignable, valid for named seller at specified place. Display conspicuously."))⟩
def moved : Article "CA:6068" := ⟨direct (fun noticeComplete : Bool => noticeComplete)
  (fun _ => "May reissue to new address without fresh application.")⟩
def again : Article "CA:6069" := ⟨direct (fun afterSuspensionOrRevocation : Bool => afterSuspensionOrRevocation)
  (fun _ => 100)⟩

structure Hearing where
  violation : Bool
  prescribedWrittenShowCauseNoticeServed : Date
  hearingHeld : Date

def eligibleRevoke (h : Hearing) :=
  h.violation && (Statute.plusDays 10 h.prescribedWrittenShowCauseNoticeServed).stamp ≤ h.hearingHeld.stamp

def revoke : Article "CA:6070" := ⟨direct eligibleRevoke (fun _ =>
  "May suspend or revoke one or more permits. Give written notice. Reissue only upon satisfaction of future compliance.")⟩

structure FinalDebt where
  outstandingFinalUnderThisPart : Bool
  currentOn6832Plan : Bool

structure Respond where
  own : FinalDebt
  individual : Bool
  controllers22971 : List FinalDebt
  ownInstallmentDefaultAfterIssuance : Bool
  writtenDenialEffectivelyServed : Option Date
  requestedInWriting : Option Date

def outstanding (p : FinalDebt) := p.outstandingFinalUnderThisPart && !p.currentOn6832Plan

def refuse (r : Respond) := outstanding r.own || (!r.individual && r.controllers22971.any outstanding)
def reconsider (r : Respond) :=
  let due := r.writtenDenialEffectivelyServed.map (Statute.plusDays 30)
  let hearing := r.writtenDenialEffectivelyServed.any (fun d => r.requestedInWriting.any
    (fun day => d.stamp ≤ day.stamp && (Statute.plusDays 30 d).stamp ≥ day.stamp))
  (refuse r,r.ownInstallmentDefaultAfterIssuance,due,hearing,
   "Consider compromise. May deny with written notice or seek revocation on later default. Proper USPS deposit has no extension. Personal or approved delivery includes listed officer. Absent timely request denial final at period end.")

def refusal : Article "CA:6070.5" := ⟨direct (fun _ => true) reconsider⟩

theorem compliant_plan (r : Respond) (i : r.individual = true) (current : r.own.currentOn6832Plan = true) :
    refuse r = false := by simp [refuse,outstanding,i,current]

def illicit : Article "CA:6071" := ⟨direct (fun sellsWithoutRequiredValidPermit : Bool => sellsWithoutRequiredValidPermit)
  (fun _ => "Seller and each corporate officer guilty of misdemeanor punishable under §7153.")⟩

structure Incurrence where
  byTransferee : Date
  taxInterestPenaltyCents : Nat
  deriving Repr, ToJson, FromJson

structure Predecessor where
  transfer : Date
  failedToSurrender : Bool
  knewOrShouldKnowPermitUsed : Bool
  retainedUltimateBps : Nat
  debts : List Incurrence
  deriving Repr, ToJson, FromJson

def quarterIndex (d : Date) := 4*d.year+d.quarter
def included (p : Predecessor) (i : Incurrence) :=
  p.failedToSurrender && p.knewOrShouldKnowPermitUsed && p.transfer.stamp ≤ i.byTransferee.stamp &&
    (p.retainedUltimateBps ≥ 8000 || quarterIndex i.byTransferee < quarterIndex p.transfer+4)

def exposure (p : Predecessor) :=
  ((p.debts.filter (included p)).map (·.taxInterestPenaltyCents)).sum

def former : Article "CA:6071.1" := ⟨direct (fun _ => true) exposure⟩

theorem fourth_next (p : Predecessor) (i : Incurrence) (h : p.retainedUltimateBps < 8000)
    (later : quarterIndex p.transfer + 4 ≤ quarterIndex i.byTransferee) :
    included p i = false := by simp [included,Nat.not_le.mpr h, Nat.not_lt.mpr later]

structure Liability where
  licensedPriorHolderOwesCents : Nat
  quartersLimited : Bool
  counted : List Bool
  deriving Repr, ToJson, DecidableEq

def transferred (p : Predecessor) : Except String Liability := do
  if !p.transfer.valid2025 || p.retainedUltimateBps > 10000 ||
     p.debts.any (fun i => !i.byTransferee.valid || i.byTransferee.stamp < p.transfer.stamp) then
    throw "Review transferee liabilities, transfer date and ultimate ownership"
  return ⟨exposure p,p.retainedUltimateBps < 8000,p.debts.map (included p)⟩

def predecessor (bps : Nat) : Predecessor :=
  ⟨⟨2025,3,29⟩,true,true,bps,[⟨⟨2025,12,31⟩,70000⟩,⟨⟨2026,1,1⟩,110000⟩]⟩

def inactive : Article "CA:6072" := ⟨direct
  (fun t : Bool × Bool × Bool × Nat => t.1) (fun p =>
  ("Inactive seller must surrender. Board may revoke. Interest at §6591.5 monthly or part-month rate from last day of month after reporting quarter, plus other penalties.",
    if p.2.1 && p.2.2.1 then some (p.2.2.2,max 50000 ((p.2.2.2+5)/10)) else none))⟩
-- Last conditions above are knowing issue and personal gain or evasion.

end TaxLaw.Permits
