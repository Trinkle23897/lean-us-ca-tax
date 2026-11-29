import TaxLaw.ImmediateReview
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
structure Appointment where
  receiverUnderRecognizedCourt : Bool
  taxOnBankruptcyEstate : Bool
  debtorLiabilityResJudicataInTitle11 : Bool
  previouslyAssessed : Bool
  coveredTax : Bool
def recognized (q : Appointment) :=
  q.coveredTax && !q.previouslyAssessed &&
    (q.receiverUnderRecognizedCourt || q.taxOnBankruptcyEstate || q.debtorLiabilityResJudicataInTitle11)
def insolventUS : Article "US:6871" :=
  ⟨direct recognized (fun _ => "Immediate assessment including interest and additions permitted.")⟩
def insolventCA : Article "CA:19088" := ⟨insolventUS.rule⟩
def presentClaim : Article "CA:19090" :=
  ⟨direct (fun q : Bool × Bool => q.1 || q.2)
    (fun (receiverAppointed,_pendingBankruptcy) => ("May present to court despite pending appeal.",receiverAppointed))⟩
def periodSuspended (institution : Date) (notice : Option Date) :=
  earlyAction (months institution 24) (notice.map (days 30))
def suspensionForNotice :=
  direct (fun q : Bool × Date × Option Date => q.1)
    (fun (_requiredUnderRegulation,institution,received) => (institution,periodSuspended institution received))
def failureNotice : Article "US:6872" := ⟨suspensionForNotice⟩
def fiduciaryNotice : Article "CA:19089" := ⟨suspensionForNotice⟩
theorem two_year_ceiling (d : Date) (received : Option Date) :
    (periodSuspended d received).stamp≤(months d 24).stamp := by
  unfold periodSuspended earlyAction before; split <;> omega
def unpaidInCourt : Article "US:6873" :=
  ⟨direct (fun q : Nat × Nat × Bool => q.2.2)
    (fun (allowed,paid,_noticeDemandAfterReceivership) => allowed-paid)⟩
def afterward : Article "CA:19091" :=
  ⟨direct (fun q : Nat × Nat × Date × Bool => q.2.2.2)
    (fun (allowed,paid,terminated,_noticeDemand) => (allowed-paid,months terminated 72))⟩
def rules : Article "CA:19092" :=
  ⟨direct (fun necessary : Bool => necessary) (fun _ => "FTB may prescribe regulations for Article 5.")⟩
end TaxLaw.Disputes
