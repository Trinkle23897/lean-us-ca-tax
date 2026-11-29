import TaxLaw.VoluntaryDisclosure
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
structure Listed where
  aggregateTaxLienRecordedDollars : Nat
  rankOnEligibleList : Nat
  compliantArrangementOrAcceptedResolution : Bool
  filedBankruptcyProtection : Bool
  preliminaryCertifiedNoticeAndThirtyDaysElapsedWithoutPaymentOrArrangement : Bool
  previouslyRemovedForArrangementNowDefault : Bool
  applicableRemovalEvent : Option Date
  holidays : List Date
def inclusion (p : Listed) :=
  p.aggregateTaxLienRecordedDollars>100000 && p.rankOnEligibleList≥1 && p.rankOnEligibleList≤500 &&
   !p.compliantArrangementOrAcceptedResolution && !p.filedBankruptcyProtection &&
    p.preliminaryCertifiedNoticeAndThirtyDaysElapsedWithoutPaymentOrArrangement
def debtPublicity : Article "CA:19195" := ⟨onFacts (fun p : Listed =>
  (inclusion p,p.previouslyRemovedForArrangementNowDefault,
    p.applicableRemovalEvent.bind (fun d => TraderRights.businessAfter d 5 p.holidays)))⟩
theorem excluded_ordinary (p : Listed) (bankruptcy : p.filedBankruptcyProtection) : inclusion p = false := by
  simp [inclusion,bankruptcy]
end TaxLaw.Disputes
