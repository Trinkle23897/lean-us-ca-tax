import TaxLaw.PostponedProperty

namespace TaxLaw.Postponement
open SourceReading Lean
open California (Date)

def extension (start : Nat) (goodCauseReasonableGranted : Bool) (last : Date) :=
  goodCauseReasonableGranted && last.valid &&
    (february start).stamp < last.stamp && last.stamp ≤ (fyEnd start).stamp

def extend : Article "CA:20641.5" :=
  ⟨direct (fun z : Program × Nat × Bool × Date => deferred z.1)
    (fun z => extension z.2.1 z.2.2.1 z.2.2.2)⟩

structure Postmark where
  start : Nat
  filed : Date
  closed : List Date
  goodCauseReasonableExtension : Option Date
  deriving Repr, FromJson, ToJson

/-- §20622 uses 'after October 1'. SCO's 2025 and 2026 packages include
    that day. Preserve the discrepancy rather than deciding it. -/
def file (x : Postmark) : Filing :=
  if x.start == 0 || !x.filed.valid || !x.closed.all Date.valid then .review
  else if (x.start == 2025 || x.start == 2026) && x.filed == october x.start then .instructionsDiffer
  else if x.filed.stamp ≤ (october x.start).stamp then .outside else
    match Returns.following (february x.start) x.closed with
    | none => .review
    | some endDay =>
      if x.filed.stamp ≤ endDay.stamp then .onTime
      else if x.goodCauseReasonableExtension.any (fun d =>
          extension x.start true d && x.filed.stamp ≤ d.stamp) then .controllerExtension else .outside

def timeRule := applyAll file
def ordinaryTime : Article "CA:20622" := ⟨timeRule⟩
def mobileTime : Article "CA:20639.8" := ⟨timeRule⟩
def possessionTime : Article "CA:20640.8" := ⟨timeRule⟩

theorem october_first (other : List Date) (all : other.all Date.valid)
    (projected : Option Date) : file ⟨2025,october 2025,other,projected⟩ = .instructionsDiffer := by
  simp [file,october,Date.valid,all]

theorem extension_ceiling (f : Date) (y : Nat) (g : Bool) (ok : extension y g f = true) :
    f.stamp ≤ (fyEnd y).stamp := by unfold extension at ok; grind

/-- Identify required items, never collect the underlying identifiers. -/
inductive Document where
  | suppliedControllerForm | penaltyOfPerjury | status | household | dwelling | allAdditional
  | countyAddressParcel | liensJudgmentsMortgages | certificateTitleHCD | registrationHCD
  | signedOfficerTaxAndMethod | recognitionExecutedLeaseStock | mailElection
  | additionalSecurityIfRequired | dulyExecutedIfRequested | writtenConsentDefaults | coOwnersConsent
  | certifiedInterestOrCopyWithCertifiedRecordedMemo | allHoldersAndGrantorsConsentNotice
  deriving Repr, DecidableEq, FromJson, ToJson

def requiredFiling (p : Program) : List Document :=
  [.suppliedControllerForm,.penaltyOfPerjury,.status,.household,.dwelling,.allAdditional] ++
    match p with
    | .ordinary => [.countyAddressParcel,.liensJudgmentsMortgages]
    | .cooperative => []
    | .manufactured => [.countyAddressParcel,.liensJudgmentsMortgages,.certificateTitleHCD,.registrationHCD]
    | .possessory => [.countyAddressParcel]
    | .assistance => []

def securityFiled (p : Program) : List Document := match p with
  | .cooperative => [.mailElection,.signedOfficerTaxAndMethod,.recognitionExecutedLeaseStock,
                      .additionalSecurityIfRequired]
  | .manufactured => [.dulyExecutedIfRequested,.writtenConsentDefaults,.coOwnersConsent,.additionalSecurityIfRequired]
  | .possessory => [.mailElection,.certifiedInterestOrCopyWithCertifiedRecordedMemo,
                    .allHoldersAndGrantorsConsentNotice,.dulyExecutedIfRequested,.additionalSecurityIfRequired]
  | _ => []

def missing (needs sent : List Document) := needs.filter (fun d => !sent.contains d)

/-- Reduction of lien for documentation costs. The payment
    to the collector is unchanged. -/
def lowerLien (paid actualCosts : Nat) := paid - min actualCosts 5000

theorem cost_floor (face incurred : Nat) :
    lowerLien face incurred + min face (min incurred 5000) = face ∧
      lowerLien face incurred ≤ face := by unfold lowerLien; omega

def ordinaryRequirements : Article "CA:20621" :=
  ⟨applyAll (fun z : List Document × Nat × Nat =>
    (missing (requiredFiling .ordinary) z.1,z.2.1,lowerLien z.2.1 z.2.2))⟩
def stockRequirements : Article "CA:20630.5" :=
  ⟨applyAll (fun z : Postmark × List Document => (file z.1,missing (requiredFiling .cooperative) z.2))⟩
def mobileRequirements : Article "CA:20639.9" :=
  ⟨applyAll (missing (requiredFiling .manufactured))⟩
def possessionRequirements : Article "CA:20640.9" :=
  ⟨applyAll (missing (requiredFiling .possessory))⟩

def agency (p : Program) := if deferred p then "Controller" else "Franchise Tax Board"
def form : Article "CA:20641" := ⟨applyAll (fun p => (agency p,
  "Requires information, filing, written declaration under penalty of perjury without oath, distribution statewide and furnishing upon application"))⟩
def defaultAgency : Article "CA:20642" :=
  ⟨direct Bool.not (fun _ => ("Franchise Tax Board",19501))⟩

def appointment (p : Program) :=
  direct (fun x : Program × Bool × Bool => x.1 == p && x.2.1 && x.2.2)
    (fun _ => "Controller prescribes appointment of spouse or authorized agent for eligible incapacitated claimant")
def ordinaryAppointment : Article "CA:20603" := ⟨appointment .ordinary⟩
def mobileAppointment : Article "CA:20639.7" := ⟨appointment .manufactured⟩
def possessionAppointment : Article "CA:20640.7" := ⟨appointment .possessory⟩

structure Escrow where
  debtToMaintainExistingAccount : Bool
  federalRequirementOrGuaranteedLoanRule : Bool
  impairsEarlierContract : Bool
  evidenceSubmittedAndElection : Bool
  unusedApplicablePayments : Nat

def escrowContinues (e : Escrow) := e.debtToMaintainExistingAccount ||
  e.federalRequirementOrGuaranteedLoanRule || e.impairsEarlierContract

def lender : Article "CA:20605" :=
  ⟨either Escrow.evidenceSubmittedAndElection escrowContinues
    (fun e => (false,some (e.unusedApplicablePayments,30))) (fun _ => (true,none))⟩

end TaxLaw.Postponement
