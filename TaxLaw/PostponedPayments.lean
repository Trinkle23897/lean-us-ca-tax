import TaxLaw.PostponedForms

namespace TaxLaw.Postponement
open SourceReading Lean
open California (Date)

inductive Site where
  | realty (x : Realty)
  | shares (x : Shares)
  | mobile (built : Date) (hscAndRegisteredToOccupant landAlsoOwned : Bool)
  | possession (x : OccupancyRight)
  deriving Repr, ToJson, FromJson

def track : Site → Program
  | .realty _ => .ordinary
  | .shares _ => .cooperative
  | .mobile .. => .manufactured
  | .possession _ => .possessory

def ceiling (t : Bill) : Site → Nat
  | .shares x => prescribedTax x
  | .possession q => liable q t
  | _ => attributable t

inductive Security where
  | recordedLien | sharesAndProprietaryLease | manufacturedAgreement | recordedPossessorySecurity
  deriving Repr, DecidableEq, ToJson

def instrument : Site → Security
  | .shares _ => .sharesAndProprietaryLease
  | .mobile _ _ false => .manufacturedAgreement
  | .possession _ => .recordedPossessorySecurity
  | _ => .recordedLien

def priorExcludes (p : Program) (delinquent : Bool) :=
  delinquent && (p == .manufactured || p == .possessory)

def siteOK (caPrincipal : Bool) (year : Nat) (q : Equity) : Site → Bool
  | .realty r => eligibleRealty caPrincipal r q
  | .shares s => caPrincipal && entitled s && apartment s &&
      !s.costReflectingAllocation.any (fun n => n > s.totalYearTax)
  | .mobile d ownerHere _ => caPrincipal && year ≥ 2019 && manufactured ownerHere d
  | .possession x => caPrincipal && x.firstStart ≤ year && right x && validTerm x &&
      x.principalDwellingAffixed && x.directlyLiableOrRequiredDirectPayment

def shortfall (failedWrittenRequest actualFraud : Bool) :=
  failedWrittenRequest || actualFraud

def deny : Article "CA:20643" :=
  ⟨applyAll (fun z : Bool × Bool => shortfall z.1 z.2)⟩

def correction : Article "CA:20644" :=
  ⟨direct (fun z : Nat × Nat × Bool => z.1 > z.2.1)
    (fun z => (if z.2.2 then some false else (none : Option Bool),z.1-z.2.1))⟩

def interestPayableToClaimant : Article "CA:20644.5" :=
  ⟨direct (fun x : Program × Nat => x.2 > 0) (fun _ => (0:Nat))⟩

structure Application where
  calendar : Postmark
  applicant : Person
  household : Household
  security : Equity
  home : Site
  qualifiedCaliforniaMainHomeAtRequiredDates : Bool
  bill : Bill
  delinquentAtApplicationIncludingDistrict : Bool
  docs : List Document
  soleDesignatedByDecisionOrController : Bool
  failureAfterWrittenRequest : Bool
  provedFraud : Bool
  requested : Nat
  certifiedCosts20621 : Nat
  recordedEligibilityAndMethodVerified : Option Bool
  approvedIncludingNoticeIfRequired : Option Bool
  appropriationAvailable : Option Bool
  deriving Repr, FromJson, ToJson

def amount (a : Application) := min a.requested (ceiling a.bill a.home)
def householdCents (a : Application) := income (track a.home) false a.household

inductive Reason where
  | status | home | income | equity | reverseMortgage | delinquent
  | householdDecision | writtenRequest | fraud | late | rejected
  deriving DecidableEq, Repr, ToJson

def barriers (a : Application) : List Reason :=
  let p := track a.home
  let tests : List (Reason × Bool) := [
    (.status,!owner p a.applicant),
    (.home,!siteOK a.qualifiedCaliforniaMainHomeAtRequiredDates a.calendar.start a.security a.home),
    (.income,limitTest a.calendar.start none (householdCents a) == some false),
    (.equity,!sufficient a.security || a.security.interestAdequatelyProtected == some false),
    (.reverseMortgage,!a.security.noReverseMortgage),
    (.delinquent,priorExcludes p a.delinquentAtApplicationIncludingDistrict),
    (.householdDecision,!a.soleDesignatedByDecisionOrController),
    (.writtenRequest,a.failureAfterWrittenRequest),(.fraud,a.provedFraud),
    (.late,file a.calendar == .outside),
    (.rejected,a.approvedIncludingNoticeIfRequired == some false ||
       a.recordedEligibilityAndMethodVerified == some false)]
  (tests.filter Prod.snd).map Prod.fst

inductive Status where
  | ineligible | needsReview | missingEvidence | awaitingNoticeOrSecurity
  | awaitingApproval | fundingUnconfirmed | authorized
  deriving DecidableEq, Repr, ToJson

def stage (a : Application) : Status :=
  let p := track a.home
  let timing := file a.calendar
  if (a.calendar.start != 2025 && a.calendar.start != 2026) || a.security.interestAdequatelyProtected.isNone ||
    a.bill.combinedValue == 0 || a.bill.unitValue == 0 || a.bill.unitValue > a.bill.combinedValue ||
    householdCents a < 0 || amount a == 0 || timing == .instructionsDiffer || timing == .review then .needsReview
  else if !(barriers a).isEmpty then .ineligible
  else if !(missing (requiredFiling p) a.docs).isEmpty || a.recordedEligibilityAndMethodVerified.isNone then
    .missingEvidence
  else if !(missing (securityFiled p) a.docs).isEmpty then .awaitingNoticeOrSecurity
  else if a.approvedIncludingNoticeIfRequired != some true then .awaitingApproval
  else if a.appropriationAvailable != some true then .fundingUnconfirmed
  else .authorized

def netLien (a : Application) (payment : Nat) :=
  if track a.home == .ordinary then lowerLien payment a.certifiedCosts20621 else payment

inductive Payee where
  | county | countyOrAppropriatePayee | countyOrCollectingCharterCity
  deriving DecidableEq, Repr, ToJson

def payee (p : Program) : Payee := match p with
  | .cooperative => .countyOrAppropriatePayee
  | .possessory => .countyOrCollectingCharterCity
  | _ => .county

structure Payment where
  program : Program
  householdIncomeYear : Nat
  filed : Filing
  incomeCents : Int
  propertyTaxCeilingCents : Nat
  barriers : List Reason
  filingStillRequired : List Document
  securityStillRequired : List Document
  stage : Status
  authorizedCents : Nat
  principalSecuredCents : Nat
  security : Security
  payee : Payee
  deriving DecidableEq, ToJson, Repr

/-- Authorization to the collector. No assumption a transfer
    has taken place. A pending determination never releases money. -/
def evaluate (x : Application) : Payment :=
  let p := track x.home
  let decision := stage x
  let paid := if decision == .authorized then amount x else 0
  ⟨p,incomeYear p x.calendar.start,file x.calendar,householdCents x,ceiling x.bill x.home,barriers x,
    missing (requiredFiling p) x.docs,missing (securityFiled p) x.docs,decision,paid,
    netLien x paid,instrument x.home,payee p⟩

theorem no_advance (x : Application) :
    let r := evaluate x
    r.authorizedCents ≤ r.propertyTaxCeilingCents ∧ r.principalSecuredCents ≤ r.authorizedCents ∧
      (r.stage ≠ .authorized → r.authorizedCents = 0) := by
  simp only [evaluate,amount,netLien,lowerLien,beq_iff_eq]; grind

theorem approvals_required (a : Application) (paid : 0 < (evaluate a).authorizedCents) :
    a.approvedIncludingNoticeIfRequired = some true ∧ a.appropriationAvailable = some true ∧
      barriers a = [] ∧ (a.calendar.start = 2025 ∨ a.calendar.start = 2026) := by
  have h : stage a = .authorized := by
    have w := (no_advance a).2.2
    change stage a ≠ .authorized → _ at w
    grind
  unfold stage at h
  grind

def requestRule (p : Program) :=
  direct (fun x : Application => track x.home == p) (fun x =>
    (amount x,barriers x,missing (securityFiled p) x.docs,stage x))

def collectionRule (p : Program) :=
  direct (fun x : Application => track x.home == p) evaluate

def normalRequest : Article "CA:20601" := ⟨requestRule .ordinary⟩
def normalPayment : Article "CA:20602" := ⟨collectionRule .ordinary⟩
def stockPayment : Article "CA:20630" := ⟨collectionRule .cooperative⟩
def mobileRequest : Article "CA:20639.4" := ⟨requestRule .manufactured⟩
def mobilePayment : Article "CA:20639.6" := ⟨collectionRule .manufactured⟩
def possessionRequest : Article "CA:20640.4" := ⟨requestRule .possessory⟩
def possessionPayment : Article "CA:20640.6" := ⟨collectionRule .possessory⟩

end TaxLaw.Postponement
