import TaxLaw.EarlyHiring
import TaxLaw.SalesAmendments
namespace TaxLaw.TraderRights
open SourceReading Procedure Merchants Lean

structure Direct where
  sellerPermit : Bool
  agreesAssumeRetailerTax : Bool
  facilitatesCollectionMutualConvenienceNoTaxOrCashLossFound : Bool
  accelerationDays : Nat
  permitGranted : Bool
  certificateGiven : Bool
  unpaidTimely : Bool
  misallocatedCents : Nat
  negligenceOrIntentionalDisregard : Bool
def sellerToBuyer : Article "CA:7051.1" :=
  ⟨direct (fun x : Direct => x.sellerPermit && x.agreesAssumeRetailerTax &&
      x.facilitatesCollectionMutualConvenienceNoTaxOrCashLossFound)
    (fun x => (decide (x.accelerationDays ≤ 10),"May issue under regulations. Holder directly remits with local allocations."))⟩
def agentPenalty : Article "CA:7051.2" :=
  ⟨direct Direct.permitGranted (fun x => (x.certificateGiven && x.unpaidTimely,
      if x.negligenceOrIntentionalDisregard then nearest x.misallocatedCents 10 else 0))⟩
structure Applicant where
  properlyFiled : Bool
  agreesAndCertifies : Bool
  priorCalendarOwnUseOrLeasedCostCents : Nat
  cityCountyOrBoth : Bool
  redevelopmentAgency : Bool
  coveredFirstUseLocationsRegistered : Bool
  deriving Repr, ToJson, FromJson
structure Permit where
  ordinaryEntitlement : Bool
  mandatoryRemote : Bool
  mandatoryTermMonths : Option Nat
  registerAllFirstUseLocations : Bool
  mustCertifyToRemoteRetailer : Bool
  deriving ToJson, Repr, DecidableEq
def process (newText digitalMandate : Bool) (x : Applicant) : Permit :=
  let normal := x.properlyFiled && x.agreesAndCertifies &&
    (x.priorCalendarOwnUseOrLeasedCostCents ≥ 50000000 || x.cityCountyOrBoth || (!newText && x.redevelopmentAgency))
  let needed := newText && digitalMandate
  ⟨normal,needed,if needed then some 12 else none,needed && !x.coveredFirstUseLocationsRegistered,needed⟩
structure PaymentCertificate where
  issuedByValidHolderInFormToRegisteredSeller : Bool
  beforeRevisionWithdrawalOrActualNoticeOfRevocation : Bool
  takenInGoodFaith : Bool
  salesTaxSubsequentlyFoundInstead : Bool
  firstUse : String
def reassignment (q : PaymentCertificate) :=
  let issued := q.issuedByValidHolderInFormToRegisteredSeller && q.beforeRevisionWithdrawalOrActualNoticeOfRevocation
  let relieved := issued && q.takenInGoodFaith
  (relieved,relieved && q.salesTaxSubsequentlyFoundInstead,
    if issued then some ("Self-assess use tax. Seller penalties. Local tax by first use.",q.firstUse) else none)
structure Case7051 where
  applicant : Applicant
  certificate : PaymentCertificate
  facts : SalesAct.Digital
  saleHere : Bool
def application (newText : Bool) :=
  direct (fun q : Case7051 => (decide (q.facts.year ≥ 2027)) == newText)
    (fun q =>
      let s := SalesAct.remote q.saleHere q.facts
      (if s == .requireReview then none else some (process newText (s == .buyerSelfAssessWithPermit) q.applicant),
       reassignment q.certificate))
def permitUntil : Article "CA:7051.3" := ⟨application false⟩
def permitDigital : Article "CA:7051.3" := ⟨application true⟩
theorem separate_mandate (q : Applicant) :
    (process false true q).mandatoryTermMonths = none ∧
    (process true true q).mandatoryTermMonths = some 12 := ⟨rfl,rfl⟩
end TaxLaw.TraderRights
