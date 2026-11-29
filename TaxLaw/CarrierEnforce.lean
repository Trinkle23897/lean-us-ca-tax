import TaxLaw.CarrierAssessment
namespace TaxLaw.Insurers
open Lean SourceReading
open California (Date)

def securedAmount (surplusBroker : Bool) (taxDue collectedAndUnpaid : Nat) :=
  if surplusBroker then min taxDue collectedAndUnpaid else taxDue
def lienAgainst : Article "CA:12491" :=
  ⟨direct (fun _ => true) (fun p : Bool × Nat × Nat =>
    (securedAmount p.1 p.2.1 p.2.2,"all property and franchises; judgment effect"))⟩
def lienDate : Article "CA:12492" :=
  ⟨direct (fun _ => true) (fun levyYear : Nat => (Date.mk levyYear 3 1,0,1))⟩
def corporateExecution : Article "CA:12493" :=
  ⟨direct (fun delinquent : Bool => delinquent) (fun _ => "lien has effect of execution duly levied on all property")⟩
def blockedRemoval (unpaidWithCosts : Nat) (propertySoldForPayment : Bool) :=
  unpaidWithCosts > 0 && !propertySoldForPayment
def forbidRemoval : Article "CA:12494" :=
  ⟨direct (fun _ => true) (fun p : Nat × Bool => blockedRemoval p.1 p.2)⟩
def businessEnd : Article "CA:12495" :=
  ⟨direct (fun paidAndDischargedWithCosts : Bool => !paidAndDischargedWithCosts)
    (fun _ => "bar court final bankruptcy discharge or dissolution and specified clerk or secretary filings, subject to controlling federal law")⟩

def action (due sued : Date) (onAssessment venue delinquentNow : Bool) :=
  venue && delinquentNow && Procedure.withinMonths due (if onAssessment then 24 else 48) sued
def collectionPeriod : Article "CA:12676" :=
  ⟨direct (fun _ => true) (fun p : Date × Date × Bool × Bool × Bool =>
    action p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)⟩
def collectionAction (consequence : String) :=
  direct (fun underArticle : Bool => underArticle) (fun _ => consequence)
def ordinaryProcedure : Article "CA:12677" :=
  ⟨collectionAction "Civil procedure for service of summons, pleadings, proofs, trial and appeal"⟩
def attorneyGeneral : Article "CA:12678" := ⟨collectionAction "Attorney General must prosecute"⟩
def suspendedAgent : Article "CA:12679" :=
  ⟨direct (fun p : Bool × Bool => p.1 || p.2)
    (fun p => ("summons may be served on designated agents or officers, as agents",p.2,"directors may defend if suspended"))⟩
def collectWrit : Article "CA:12680" :=
  ⟨collectionAction "attachment permitted under CCP Chapter 5 without the showing required by §485.010"⟩
def governmentProof : Article "CA:12681" :=
  ⟨direct (fun controllerOrSecretaryCertifiesUnpaid : Bool => controllerOrSecretaryCertifiesUnpaid)
    (fun _ => "prima facie evidence of assessment, delinquency, amount, debt and legal compliance")⟩
def governmentPayment : Article "CA:12682" :=
  ⟨direct (fun judgmentRecovered : Bool => judgmentRecovered) (fun _ => Office.stateController)⟩
def errorRecovery : Article "CA:12691" :=
  ⟨direct (fun p : Bool × Nat => p.1 && p.2 > 0)
    (fun p => (p.2,"Controller in State's name may recover erroneous amount; Attorney General prosecutes in competent county with an AG office"))⟩

structure License where
  unpaidPrincipalInterestPenaltyDec10 : Debt
  delinquentPrecedingJune : Bool
  daysDelinquentAssessment : Nat
  writtenHearingNoticeDays : Nat
  hearingHeld : Bool
  agencySatisfiedEntirelyPaidByHearing : Bool
  revokedUnderPart : Bool
  originalTermStillOpen : Bool
  insuranceBalancesPaidSince : Bool
  restorationFeePaidDollars : Nat
  deriving Repr, ToJson, FromJson
def decemberList (x : License) :=
  totalDebt x.unpaidPrincipalInterestPenaltyDec10 > 0 &&
    (x.delinquentPrecedingJune || x.daysDelinquentAssessment > 30)
def mustRevoke (x : License) :=
  decemberList x && x.writtenHearingNoticeDays ≥ 10 && x.hearingHeld &&
    !x.agencySatisfiedEntirelyPaidByHearing
def mayRestore (x : License) :=
  x.revokedUnderPart && x.originalTermStillOpen && x.insuranceBalancesPaidSince &&
    x.restorationFeePaidDollars ≥ 500

def decemberReport : Article "CA:12801" :=
  ⟨direct decemberList (fun x => (x.unpaidPrincipalInterestPenaltyDec10,"Controller sends names and amounts December 10–15"))⟩
def revokeCertificate : Article "CA:12802" :=
  ⟨direct decemberList (fun x => (10,mustRevoke x))⟩
def restoreCertificate : Article "CA:12803" := ⟨direct (fun _ => true) mayRestore⟩
def barredAct (purportsOrAttemptsSuspendedDomesticRights attemptsIntrastateForForfeitedForeign : Bool) :=
  purportsOrAttemptsSuspendedDomesticRights || attemptsIntrastateForForfeitedForeign
def barredBusiness : Article "CA:12832" :=
  ⟨direct (fun p : Bool × Bool × Bool => barredAct p.1 p.2.1)
    (fun p => ("misdemeanor",if p.2.2 then some (2000,1,"up to either or both dollars and county jail years") else none))⟩
def territorialJurisdiction : Article "CA:12833" :=
  ⟨direct (fun anyPartThere : Bool => anyPartThere) (fun _ => "county has jurisdiction")⟩
def suspensionProof : Article "CA:12834" :=
  ⟨direct (fun certifiedControllerListCopy : Bool => certifiedControllerListCopy)
    (fun _ => "admissible instead of original record and prima facie evidence of its statements")⟩

structure Authority where
  mustReport : Bool
  noticeTooShortToProceed : Bool
  revocationRequiredAtHearing : Bool
  discretionaryRestorationPermitted : Bool
  deriving DecidableEq, Repr, ToJson
def licenseCase (x : License) : Authority :=
  ⟨decemberList x,decemberList x && x.writtenHearingNoticeDays < 10,mustRevoke x,mayRestore x⟩
def hearingRights (fee : Nat) (paidBefore := false) : License :=
  ⟨⟨5,0,110000⟩,false,31,10,true,paidBefore,!paidBefore,true,true,fee⟩

theorem cure_is_different (x : License) (h : x.agencySatisfiedEntirelyPaidByHearing)
    (ended : x.originalTermStillOpen = false) :
    mustRevoke x = false ∧ mayRestore x = false := by simp [mustRevoke,mayRestore,h,ended]
theorem lien_amount (d c : Nat) :
    securedAmount true d c ≤ c ∧ securedAmount false d c = d ∧ blockedRemoval d true = false := by
  simp [securedAmount,blockedRemoval,Nat.min_le_right]
end TaxLaw.Insurers
