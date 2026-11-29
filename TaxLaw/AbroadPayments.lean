import TaxLaw.SaleEscrow
namespace TaxLaw.Withheld
open Lean SourceReading

inductive Recipient where
  | nonresidentIndividual | foreignPartnership | foreignCompany
  | possession881bException | puertoRicoEligibleDividend | exemptSubject511 | foundation4948a
  deriving DecidableEq, Repr, ToJson, FromJson
inductive Kind where
  | otherEnumerated | personalServices | eligibleVisaScholarship | trainedPerDiem
  | exemptAnnuity | portfolioInterest (knowsDefect : Bool) | deposit871i | exempt871j | none
  deriving DecidableEq, Repr, ToJson, FromJson
structure Payment where
  payee : Recipient
  category : Kind
  domesticSource : Bool
  amountSubjectDollars : Nat
  validConnectedIncomeCertificate : Bool
  specialWaiver : Bool
  organizationIncomeSubjectUnderRegulations : Bool
  confirmedTreatyMaximumBP : Option Nat
  deriving Repr, ToJson, FromJson
def categorical : Kind → Bool
  | .none | .trainedPerDiem | .exemptAnnuity | .portfolioInterest false | .deposit871i | .exempt871j => true
  | _ => false
def standardRate (p : Payment) : Nat :=
  if !p.domesticSource || p.specialWaiver || p.payee == .possession881bException ||
      categorical p.category then 0 else
  if p.payee == .exemptSubject511 && !p.organizationIncomeSubjectUnderRegulations then 0 else
  if p.payee == .foundation4948a then (if p.organizationIncomeSubjectUnderRegulations then 400 else 0) else
  if p.category == .eligibleVisaScholarship && p.payee == .nonresidentIndividual then 1400 else
  if p.category != .personalServices && p.validConnectedIncomeCertificate then 0 else
  if p.payee == .puertoRicoEligibleDividend then 1000 else 3000
def thirdRate (q : Payment) := min (standardRate q) (q.confirmedTreatyMaximumBP.getD 3000)
def chapterThree (p : Payment) := cents p.amountSubjectDollars (thirdRate p)
def foreignPeople : Article "US:1441" :=
  ⟨direct (fun p => p.payee == .nonresidentIndividual || p.payee == .foreignPartnership) chapterThree⟩
def foreignCompanies : Article "US:1442" :=
  ⟨direct (fun p => p.payee == .foreignCompany || p.payee == .possession881bException ||
    p.payee == .puertoRicoEligibleDividend) chapterThree⟩
def nontaxable : Article "US:1443" :=
  ⟨direct (fun p => p.payee == .exemptSubject511 || p.payee == .foundation4948a) chapterThree⟩
-- US citizens, resident aliens and US corporations, Virgin Islands sources.
def islandCap : Article "US:1444" :=
  ⟨direct (fun x : Bool × Nat × Nat => x.1) (fun x => min x.2.1 x.2.2)⟩
theorem services_not_automatic (p : Payment) (t : p.category = .personalServices)
    (u : p.domesticSource) (w : p.specialWaiver = false) (k : p.payee = .nonresidentIndividual) :
    standardRate p = 3000 := by simp [standardRate,t,u,w,k,categorical]

-- Facts after applicable regulations, IGAs, qualifying obligations
-- and grandfathering. Avoid collecting actual identities in this API.
def usOwner (specified anyTrustGrantor investmentEntity : Bool) (holding total : Nat) :=
  specified && (anyTrustGrantor ||
     (total > 0 && holding ≤ total && 10*holding > (if investmentEntity then 0 else total)))
def ownershipDisclosure : Article "US:1473" :=
  ⟨direct (fun _ : Bool × Bool × Bool × Nat × Nat => true)
    (fun x => usOwner x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)⟩
inductive Financial where
  | notApplicable
  | ffi (documentedOrExcepted : Bool)
  | nffe (excepted certifiedNoOwners allOwnersReported unreliable : Bool)
  deriving DecidableEq, Repr, ToJson, FromJson
def failCompliance : Financial → Bool
  | .notApplicable => false
  | .ffi ok => !ok
  | .nffe e allNone reported defect => !e && (defect || (!allNone && !reported))
def fourth (withholdable : Bool) (p : Financial) (gross : Nat) :=
  if withholdable && failCompliance p then cents gross 3000 else 0
def financialInstitution : Article "US:1471" :=
  ⟨direct (fun x : Bool × Bool × Nat => x.1) (fun x => fourth x.1 (.ffi x.2.1) x.2.2)⟩
def nonfinancialInstitution : Article "US:1472" :=
  ⟨direct (fun x : Financial × Nat => match x.1 with | .nffe .. => true | _ => false)
    (fun x => fourth true x.1 x.2)⟩
theorem different_thresholds :
    usOwner true false false 1 10 = false ∧ usOwner true false true 1 10 = true ∧
    failCompliance (.nffe false true false true) = true := by decide +kernel
end TaxLaw.Withheld
