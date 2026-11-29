import TaxLaw.PostponedPayments

namespace TaxLaw.Postponement
open Lean SourceReading
open California (Date)

inductive Pledge where
  | home | termAssignment | ownedOrLeasedImprovements | perfectedAdditionalCollateral
  deriving DecidableEq

structure Proof where
  requiredByController : List Pledge
  furnished : List Pledge
  otherLegalOwnerAndAllJuniorLiensWrittenConsentDefaults : Bool
  allCoownersAgreed : Bool
  allCoholdersFeeOwnerAndContinuingPriorInterestsSigned : Bool
  grantorNoticeOfTerminatingOrDiminishingDefault : Bool

def types (mobile : Bool) : List Pledge :=
  if mobile then [.home,.perfectedAdditionalCollateral]
  else [.termAssignment,.ownedOrLeasedImprovements,.perfectedAdditionalCollateral]

def hasSecurity (mobile : Bool) (x : Proof) :=
  x.requiredByController.all (fun q => (types mobile).contains q && x.furnished.contains q) &&
  (if mobile then x.otherLegalOwnerAndAllJuniorLiensWrittenConsentDefaults && x.allCoownersAgreed
   else x.allCoholdersFeeOwnerAndContinuingPriorInterestsSigned && x.grantorNoticeOfTerminatingOrDiminishingDefault)

def mobileSecurity : Article "CA:20639.5" := ⟨applyAll (hasSecurity true)⟩
def possessorySecurity : Article "CA:20640.5" := ⟨applyAll (hasSecurity false)⟩

def priorityDate (locallyRecordedWithConsents descriptionSmallerThanParcel referenceToWholeRecord : Bool)
    (recorded : Date) : Option Date :=
  if locallyRecordedWithConsents && (!descriptionSmallerThanParcel || referenceToWholeRecord) &&
    recorded.valid then some recorded else none

def recordRule (p : Program) (moreNames : List String) :=
  direct (fun z : Program × Nat => z.1 == p && z.2 > 0)
    (fun _ => ("Controller maintains names, addresses and required additional information",
      "claimant" :: moreNames))

def stockRecords : Article "CA:20632" := ⟨recordRule .cooperative ["cooperative"]⟩
def mobileRecords : Article "CA:20639.10" := ⟨recordRule .manufactured ["legal owner","each consenting party"]⟩
def possessionRecords : Article "CA:20640.10" := ⟨recordRule .possessory ["fee owner","each consenting party"]⟩

structure Repayment where
  erroneouslyGranted : Bool := false
  cessationNotMedical : Bool := false
  disposalOfInterest : Bool := false
  died : Bool := false
  continuingSpouse : Bool := false
  continuingSpousePreviouslyApproved : Bool := false
  otherQualifiedContinues : Bool := false
  permittedSuccessorDiedOrMoved : Bool := false
  borrowerBreachToSeniorHolder : Bool := false
  breachRecognitionByEither : Bool := false
  termExpired : Bool := false
  otherRequiredBreachToSenior : Bool := false
  defaultToLegalOwnerOrJuniorLien : Bool := false
  laterTaxUnpaidOrTransferred : Bool := false
  refinancing : Bool := false
  reverseMortgageProgram : Bool := false
  deriving Repr, FromJson, ToJson

/-- The specific RTC triggers of the three special chapters.
    General Government Code triggers remain separate. -/
def continues (p : Program) (r : Repayment) :=
  if p == .manufactured then r.continuingSpouse && r.continuingSpousePreviouslyApproved
  else r.continuingSpouse || r.otherQualifiedContinues

def comesDue (p : Program) (r : Repayment) : Bool :=
  r.erroneouslyGranted || r.cessationNotMedical || r.disposalOfInterest ||
    r.permittedSuccessorDiedOrMoved || (r.died && !(continues p r)) ||
    match p with
    | .cooperative => r.borrowerBreachToSeniorHolder || r.breachRecognitionByEither
    | .manufactured => r.defaultToLegalOwnerOrJuniorLien || r.laterTaxUnpaidOrTransferred ||
        r.refinancing || r.reverseMortgageProgram
    | .possessory => r.termExpired || r.borrowerBreachToSeniorHolder || r.otherRequiredBreachToSenior
    | _ => false

def debtRule (p : Program) :=
  either (fun _ : Repayment × Nat => true) (fun x => comesDue p x.1)
    (fun _ => 0) Prod.snd

def stockDue : Article "CA:20634" := ⟨debtRule .cooperative⟩
def mobileDue : Article "CA:20639.11" := ⟨debtRule .manufactured⟩
def possessorDue : Article "CA:20640.11" := ⟨debtRule .possessory⟩

def survivor (approved : Bool) : Repayment :=
  {died := true, continuingSpouse := true, continuingSpousePreviouslyApproved := approved}

theorem surviving_spouse_rules :
    comesDue .cooperative (survivor false) = false ∧
    comesDue .manufactured (survivor false) = true ∧
    comesDue .manufactured (survivor true) = false ∧
    comesDue .possessory {survivor false with termExpired := true} = true := by decide +kernel

def accrue (old advanced accruedInterest paid creditedAssistance : Nat) :=
  let charges := old+advanced+accruedInterest
  (charges-paid-creditedAssistance,paid+creditedAssistance-charges)

/-- Simple interest on unchanged principal, any integral number
    of months, with just the displayed total rounded to cents. -/
def interestForMonths (principal elapsed : Nat) := (principal*elapsed+120)/240

def account : Article "CA:20635" := ⟨applyAll (fun z : Nat × Nat × Nat × Nat × Nat =>
  accrue z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)⟩

def addSurvivor : Article "CA:20636" :=
  ⟨direct (fun z : Bool × Nat × Nat => z.1) (fun z => z.2.1+z.2.2)⟩

theorem money_traced (old advanced i paid grant : Nat) :
    let z := accrue old advanced i paid grant
    z.1+paid+grant = old+advanced+i+z.2 ∧ (z.2 = 0 ∨ z.1 = 0) := by simp only [accrue]; omega

theorem simple_interest_example :
    interestForMonths 100000 1 = 417 ∧ interestForMonths 100000 12 = 5000 := by decide

structure Enforcement where
  demandClaimantEstateOrCoholder : Bool
  directDGSSale : Bool
  directSeizure : Bool
  firstOfferSharesToCorporationAtMarket : Bool
  requestAttorneyGeneral : Bool
  additionalForeclosure : Bool
  deriving DecidableEq, Repr

/-- Discretionary powers MAY be exercised jointly. Holder class
    follows the particular shares, registration card or agreement. -/
def recover (p : Program) : Enforcement :=
  ⟨true,true,p == .manufactured,p == .cooperative,true,p != .cooperative⟩

def permission (p : Program) :=
  direct (fun z : Program × Bool => z.1 == p && z.2) (fun _ => recover p)

def recoverStock : Article "CA:20637" := ⟨permission .cooperative⟩
def recoverMobile : Article "CA:20639.12" := ⟨permission .manufactured⟩
def recoverPossession : Article "CA:20640.12" := ⟨permission .possessory⟩

def writtenStatus : Article "CA:20638" :=
  ⟨direct (fun z : Bool × Bool × Nat × Nat × Nat => z.1 && z.2.1)
     (fun z => (z.2.2.1+z.2.2.2.1,min 3000 z.2.2.2.2))⟩

end TaxLaw.Postponement
