import TaxLaw.WaterElection

namespace TaxLaw.Multistate
open Lean SourceReading

/-- One failure for one year, days net of reasonable cause, granted
    extensions and the portion of (c)'s period suspended by (i). -/
def failedYear (days : Nat) : Nat := 1000+min 24000 (1000*((days-90+29)/30))

structure Production where
  underElection : Bool
  failureForYear : Bool
  reasonableCause : Bool
  onlyForeignPenaltyBasis : Bool
  inCameraAccepted : Bool
  netContinuingDaysAfterFailureNotice : Nat
  normalProcedureExhausted : Bool
  registeredOrCertifiedToLastAddress : Bool
  specifiesTimePlaceDeficiencyMaterialsConsequences : Bool
  substantialComplianceDay : Option Nat
  daySinceMailingRequest : Nat
  civilIssueOnFTBMotion : Bool
  proceedingPending : Bool
  appealPending : Bool
  deriving Repr, ToJson, FromJson

def timelyChallenge (day : Nat) := decide (day ≤ 90)
def timelyDocuments (day : Nat) := decide (day < 90)
def formal (r : Production) :=
  r.normalProcedureExhausted && r.registeredOrCertifiedToLastAddress &&
    r.specifiesTimePlaceDeficiencyMaterialsConsequences
def documentExcuse (r : Production) :=
  r.reasonableCause && (!r.onlyForeignPenaltyBasis || r.inCameraAccepted)

structure Remedies where
  penalty : Nat
  courtMayExclude : Bool
  mayChallenge : Bool
  suspendsPenaltyClock : Bool
  suspendsLimitationClock : Bool
  deriving Repr, ToJson, DecidableEq

def remedies (r : Production) : Remedies :=
  if !r.underElection then ⟨0,false,false,false,false⟩ else
  ⟨if r.failureForYear && !r.reasonableCause then failedYear r.netContinuingDaysAfterFailureNotice else 0,
   formal r && r.daySinceMailingRequest ≥ 90 && !r.substantialComplianceDay.any timelyDocuments &&
     !documentExcuse r && r.civilIssueOnFTBMotion,
   formal r && timelyChallenge r.daySinceMailingRequest,
   r.proceedingPending, r.proceedingPending || r.appealPending⟩

def response : Article "CA:25112" := ⟨direct Production.underElection remedies⟩

def documents (day : Nat) : Production :=
  ⟨true,true,false,false,false,day,true,true,true,none,day,true,false,false⟩

theorem limited_increase (n : Nat) : 1000 ≤ failedYear n ∧ failedYear n ≤ 25000 := by
  unfold failedYear; omega

theorem different_clocks :
    (remedies (documents 90)) = ⟨1000,true,true,false,false⟩ ∧
    (remedies (documents 91)) = ⟨2000,true,false,false,false⟩ ∧
    failedYear 120 = 2000 ∧ failedYear 121 = 3000 := by decide +kernel

structure DetailAudit where
  returnsSubject : Bool
  parties : Parties
  intangibleTransfer : Bool
  detailedIRS482orN : Bool
  adjustmentOrNoneMadeOrProposed : Bool
  relatesToInclusion : Bool
  errorShown : Bool
  minimalFederalChangeShown : Bool
  substantiallySameFederalResult : Bool

def presumed (a : DetailAudit) :=
  a.detailedIRS482orN && a.adjustmentOrNoneMadeOrProposed && a.relatesToInclusion &&
    !(a.errorShown || a.minimalFederalChangeShown || a.substantiallySameFederalResult)

def mustExamine : Article "CA:25114" :=
  ⟨direct DetailAudit.returnsSubject (fun a =>
    (mayCombine a.parties, a.intangibleTransfer, presumed a, "FTB must examine"))⟩

theorem no_inference (x : DetailAudit) (missing : x.detailedIRS482orN = false) :
    presumed x = false := by simp [presumed,missing]

end TaxLaw.Multistate
