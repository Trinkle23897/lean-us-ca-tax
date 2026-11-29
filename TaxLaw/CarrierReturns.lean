import TaxLaw.CarrierLate
namespace TaxLaw.Insurers
open Lean SourceReading

/-- The actor is the one named in the printed statute. Resolve substitutions
    of administering agencies, e-filing and special due dates separately. -/
inductive BusinessLine where
  | lifeWithOrWithoutDisability | ocean | title | other
  deriving Repr, DecidableEq, ToJson, FromJson
def forms (year : Nat) (lines : List BusinessLine) :=
  lines.eraseDups.map fun k => (k,annualDay year (k == .ocean))
def returnsRequired : Article "CA:12302" :=
  ⟨direct (fun p : Nat × List BusinessLine => !p.2.isEmpty)
      (fun p => (forms p.1 p.2,Office.insuranceCommissioner,2,"basis, computation, prepayments and requested information"))⟩

inductive Signer where
  | principalOrExecutive | foreignResidentManager | alienUSManager | other
  deriving DecidableEq
def validSigner (foreign alien underOathOrDeclaration : Bool) (s : Signer) :=
  underOathOrDeclaration && (s == .principalOrExecutive ||
    (foreign && s == .foreignResidentManager) || (alien && s == .alienUSManager))
def verifiedSignature : Article "CA:12303" :=
  ⟨direct (fun _ => true) (fun p : Bool × Bool × Bool × Signer => validSigner p.1 p.2.1 p.2.2.1 p.2.2.2)⟩
def formUnobtainable : Article "CA:12304" :=
  ⟨direct (fun _ => true) (fun p : Bool × Bool => (p.1,"supply on application",p.2,"timely return duty survives"))⟩
def remittance : Article "CA:12305" :=
  ⟨direct (fun _ => true) (fun p : Nat × Nat =>
      (2, Office.insuranceCommissioner,Office.stateController,p.1-p.2))⟩
def subsequentAmounts : Article "CA:12601" :=
  ⟨direct (fun remittedOnOriginal : Bool => !remittedOnOriginal) (fun _ => Office.stateController)⟩

def retaliatoryReturns : Article "CA:12281" :=
  ⟨direct (fun p : Nat × Bool × Bool => p.2.1 || p.2.2)
    (fun p => (if p.2.1 then some (annualDay p.1 false) else none,
      if p.2.2 then some (annualDay p.1 true) else none, 2,Office.insuranceCommissioner))⟩
def retaliatoryAssess : Article "CA:12288" :=
  ⟨direct (fun isRetaliatory : Bool => isRetaliatory) (fun _ => "may assess a deficiency in the same manner")⟩
def otherRemedies : Article "CA:12289" :=
  ⟨direct (fun p : Bool × Bool => p.1 && !p.2)
    (fun _ => "apply nonconflicting administration provisions and rights and remedies under this part")⟩

def copyToBoard : Article "CA:12411" :=
  ⟨direct (fun returnReceived : Bool => returnReceived)
    (fun _ => (Office.insuranceCommissioner,Office.equalization,"forward duplicate promptly"))⟩
def reportedAssessment : Article "CA:12412" :=
  ⟨direct (fun p : Bool × Nat => p.1) (fun p => (Office.equalization,p.2,"assess upon receipt using reported data"))⟩
def initialNotice : Article "CA:12413" :=
  ⟨direct (fun _ => true) (fun p : Nat × Nat =>
     ([Office.insuranceCommissioner,.stateController],p.1 != p.2,"prompt notice also to insurer if different"))⟩

def allowedOffset (overpaid otherYear penalties interest : Nat) :=
  min overpaid (otherYear+penalties+interest)
def offsetMax := direct (fun _ => true) (fun p : Nat × Nat × Nat × Nat =>
  allowedOffset p.1 p.2.1 p.2.2.1 p.2.2.2)
def assessOffset : Article "CA:12414" := ⟨offsetMax⟩
def deficiencyOffset : Article "CA:12426" := ⟨offsetMax⟩

structure Exam where
  insurerOrSurplusBroker : Bool
  filedReturn : Bool
  reportedAndIfInsurerAssessedCents : Nat
  correctOrEstimatedCents : Nat
  requestedMissingReturn : Bool
  demandExpiredUnanswered : Bool
  commissionerChoseEstimate : Bool
  submittedToBoardInWritingWithBasisAndComputation : Bool
  deriving Repr, ToJson, FromJson
def available (x : Exam) :=
  x.insurerOrSurplusBroker && (x.filedReturn ||
    ((!x.requestedMissingReturn || x.demandExpiredUnanswered) && x.commissionerChoseEstimate))
def proposal (x : Exam) :=
  if available x then some (x.correctOrEstimatedCents-
    (if x.filedReturn then x.reportedAndIfInsurerAssessedCents else 0)) else none
def mustAssess (x : Exam) :=
  x.submittedToBoardInWritingWithBasisAndComputation && (proposal x).any (· > 0)

def checkReturn : Article "CA:12421" :=
  ⟨direct (fun x : Exam => x.insurerOrSurplusBroker && x.filedReturn)
    (fun x => ("examine all information as soon as practicable and determine correct tax",x.correctOrEstimatedCents))⟩
def deficiencyInWriting : Article "CA:12422" :=
  ⟨direct (fun x => x.filedReturn && (proposal x).any (· > 0)) proposal⟩
def estimateMissing : Article "CA:12423" :=
  ⟨direct (fun x => x.insurerOrSurplusBroker && !x.filedReturn)
    (fun x => ("may demand by mail or estimate from available information; submit estimate with basis",proposal x))⟩
def onProposal : Article "CA:12424" := ⟨direct mustAssess proposal⟩
def multipleYears : Article "CA:12425" :=
  ⟨direct (fun p : Nat × Nat => 0 < p.1 && 0 < p.2) (fun _ => "one or more proposals or assessments for one or more years permitted")⟩
def notifyAssessed : Article "CA:12427" :=
  ⟨direct (fun assessed : Bool => assessed) (fun _ => "board must promptly notify the insurer or surplus broker")⟩
def notifyOfficials : Article "CA:12435" :=
  ⟨direct (fun notice : Bool => notice)
    (fun _ => ([Office.insuranceCommissioner,.stateController],"controller records assessments and payments"))⟩

theorem no_assessment_waiting (x : Exam) (missing : !x.filedReturn)
    (asked : x.requestedMissingReturn) (waiting : !x.demandExpiredUnanswered) :
    proposal x = none ∧ mustAssess x = false := by
  simp_all [proposal,mustAssess,available]

end TaxLaw.Insurers
