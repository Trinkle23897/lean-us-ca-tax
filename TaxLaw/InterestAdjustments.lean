import TaxLaw.OverpaidChecks
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
inductive Kinds where
  | tax | specified19131or32or64 | otherAssessable
def dueDates (q : Remedy.Arrear) (kind : Kinds) :=
  let d := match kind with
    | .tax => Remedy.DebtClass.tax
    | .specified19131or32or64 => .addition6651a1Or6653OrPartII
    | .otherAssessable => .ordinaryPenalty
  Remedy.underPeriod {q with debt := d} (days 15 q.demand)
def periods : Article "CA:19101" :=
  ⟨onFacts (fun q : Remedy.Arrear × Kinds => dueDates q.1 q.2)⟩
def auditorDelay : Article "CA:19105" :=
  ⟨direct (fun q : Bool × Date × Date => q.1 && (days 45 q.2.1).stamp<q.2.2.stamp)
     (fun (_individualOrFiduciary,finalReview,sent) => (days 45 finalReview,sent))⟩
structure Credit where
  availableInPeriod : Bool
  canAssessInPeriod : Bool
  bothSpousesTimelyConsentedInWriting : Bool
  overpaidAt : Date
  overpayment : Nat
  deficiency : Nat
def credit (q : Credit) := min q.deficiency q.overpayment
def settled (q : Credit) := (q.overpaidAt,credit q,q.deficiency-credit q,q.overpayment-credit q)
def spouseCredit : Article "CA:19107" :=
  ⟨direct (fun q : Credit => q.bothSpousesTimelyConsentedInWriting) settled⟩
def yearCredit : Article "CA:19108" :=
  ⟨direct (fun q : Credit => q.availableInPeriod && q.canAssessInPeriod) settled⟩
def relatedCredit : Article "CA:19110" :=
  ⟨direct (fun q : Credit × Bool => q.2 && q.1.availableInPeriod && q.1.canAssessInPeriod)
    (fun (terms,_specifiedSameYearRelatedCorrection) => settled terms)⟩
theorem offset_conserves (q : Credit) :
    (settled q).2.2.1 + credit q = q.deficiency ∧ (settled q).2.2.2 + credit q = q.overpayment := by
  simp only [settled, credit]; omega
def creditedAmount : Article "CA:19113" :=
  ⟨direct (fun q : Credit × Bool => q.2) (fun (s,_overpaymentInterestOtherwiseAccruing) => credit s)⟩
def sameAsTax : Article "CA:19114" :=
  ⟨onFacts (fun underlyingTaxCollectible : Bool => underlyingTaxCollectible)⟩
def computationRequest : Article "CA:19117" :=
  ⟨onFacts (fun requested : Bool => ("Include section and description on individual's interest notice.",requested))⟩
structure Area where
  qualifyingFederalOrStateEmergency : Bool
  locatedAndAffectedByLoss : Bool
  filingAndPaymentExtendedPenaltiesWaived : Bool
  governmentDisasterDelayInCorrespondenceRequiringResponse : Bool
  requestedInWriting : Bool
def disasterRelief (a : Area) :=
  (a.qualifyingFederalOrStateEmergency && a.locatedAndAffectedByLoss && a.filingAndPaymentExtendedPenaltiesWaived,
   a.qualifyingFederalOrStateEmergency && a.governmentDisasterDelayInCorrespondenceRequiringResponse && a.requestedInWriting)
def disaster : Article "CA:19109" := ⟨onFacts disasterRelief⟩
def hardship : Article "CA:19112" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
      let (individualOrFiduciaryDemonstratesSoleExtremeDisabilityOrCatastropheCause,granted,tainted) := q
      (individualOrFiduciaryDemonstratesSoleExtremeDisabilityOrCatastropheCause,granted && tainted))⟩
end TaxLaw.Disputes
