import TaxLaw.ApprovedLease
namespace TaxLaw.Shops
open SourceReading
def streamName : Article "CA:6025" := ⟨name 6025 "Streamlined Sales Tax Project"⟩
structure Streamlined where
  statesOrDCSignatory : Bool
  jointlyCertified : Bool
  computesLiabilityJurisdictionAndRecord : Bool
  agentHandlesAllSalesTaxFunctions : Bool
def certifiedStream : Article "CA:6026" :=
  ⟨direct (fun _ : Streamlined => true) (fun q =>
    (q.statesOrDCSignatory,q.jointlyCertified && q.computesLiabilityJurisdictionAndRecord,
                           q.jointlyCertified && q.agentHandlesAllSalesTaxFunctions))⟩
def board : Article "CA:6027" :=
  ⟨direct (fun _ : Bool => true) (fun authorizedMeeting : Bool =>
    (["Senate majority","Senate minority","Assembly majority","Assembly minority","BOE","FTB","Finance"],
       authorizedMeeting,"represent and vote for state; report and recommend legislative changes quarterly"))⟩
def stateLaws : Article "CA:6028" :=
  ⟨direct (fun _ : Bool => true) (fun enactedSeparately : Bool => (false,enactedSeparately))⟩

structure Agreement where
  stateRatesRestricted : Bool
  uniformSourcingExemptionsRemittanceReturns : Bool
  centralRegistration : Bool
  noNexusFromRegistrationAndCollectionAlone : Bool
  uniformBasesStateAdminLimitsDatesNoticesForLocal : Bool
  allowancesAndJointCostStudyPermitted : Bool
  priorAndContinuingCompliance : Bool
  privacyAndConfidentiality : Bool
  privateAndNonmemberAdvisoryCouncils : Bool
def permission (x : Agreement) :=
  x.stateRatesRestricted && x.uniformSourcingExemptionsRemittanceReturns &&
  x.centralRegistration && x.noNexusFromRegistrationAndCollectionAlone &&
  x.uniformBasesStateAdminLimitsDatesNoticesForLocal && x.allowancesAndJointCostStudyPermitted &&
  x.priorAndContinuingCompliance && x.privacyAndConfidentiality && x.privateAndNonmemberAdvisoryCouncils
def stateEntry : Article "CA:6029" := ⟨direct (fun _ : Agreement => true) permission⟩
def accord : Article "CA:6030" :=
  ⟨direct Streamlined.statesOrDCSignatory (fun _ => "cooperative administration under state law")⟩
def beneficiaries : Article "CA:6031" :=
  ⟨direct (fun _ : Bool => true) (fun memberState : Bool =>
      (memberState,"no private cause or defense and no invalidation for conflict"))⟩
theorem cannot_join (q : Agreement) (p : q.privacyAndConfidentiality = false) :
    permission q = false := by simp [permission,p]
end TaxLaw.Shops
