import TaxLaw.AnnualUseRegistration
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AdmissionToRetailAgreementQuestion where
  | ca6026 (facts : AgreementParty)
  | ca6027 (facts : GovernanceSeats)
  | ca6029 (facts : RequiredAgreementTerms)
  | ca6031 (facts : AgreementParty)
  deriving Repr, ToJson, FromJson

def admissionToRetailAgreementPlan : AdmissionToRetailAgreementQuestion → Plan RegionalEffect
  | .ca6026 x => interstatePartyRows "6026" x
  | .ca6027 x => governanceRows "6027" x
  | .ca6029 x => interstateTermsRows "6029" x
  | .ca6031 x => interstatePartyRows "6031" x

abbrev admissionToRetailAgreementRule := readPlan admissionToRetailAgreementPlan
theorem admissionToRetailAgreement_cases (key : String) (x : AdmissionToRetailAgreementQuestion) (v : Judgments RegionalEffect) :
    resolve (admissionToRetailAgreementRule key) x = some v ↔ permits (admissionToRetailAgreementRule key) x v :=
  prescribed_effect _ _ _

inductive MarketParticipantsAndCapQuestion where
  | ca6041 (facts : (California.Date × RetailTransactionsLaw.Listing))
  | ca6041x2 (facts : RetailTransactionsLaw.FeeScope)
  | ca6041x5 (facts : (California.Date × RetailTransactionsLaw.Listing))
  | ca6041x6 (facts : PassengerBroker)
  | ca6044 (facts : PlatformTotals)
  | ca6047 (facts : HistoricPlatformClaim)
  | ca6049x5 (facts : RetailTransactionsLaw.Operation)
  deriving Repr, ToJson, FromJson

def marketParticipantsAndCapPlan : MarketParticipantsAndCapQuestion → Plan RegionalEffect
  | .ca6041 x => platformRoleRows "6041" x
  | .ca6041x2 x => part30Rows "6041.2" x
  | .ca6041x5 x => platformDeliveryRows "6041.5" x
  | .ca6041x6 x => passengerBrokerRows "6041.6" x
  | .ca6044 x => exchangeVolumeRows "6044" x
  | .ca6047 x => platformReliefRows "6047" x
  | .ca6049x5 x => marketActRows "6049.5" x

abbrev marketParticipantsAndCapRule := readPlan marketParticipantsAndCapPlan
theorem marketParticipantsAndCap_cases (key : String) (x : MarketParticipantsAndCapQuestion) (v : Judgments RegionalEffect) :
    resolve (marketParticipantsAndCapRule key) x = some v ↔ permits (marketParticipantsAndCapRule key) x v :=
  prescribed_effect _ _ _

inductive RetailEngagementAndReceiptsQuestion where
  | ca6203v20113132 (facts : DealerOrder)
  | ca6203v2019345 (facts : DealerOrder)
  | ca6203v201954 (facts : DealerOrder)
  | ca6203x1 (facts : LateEconomicDealer)
  | ca6202 (facts : UseReceiptLedger)
  | ca6202x7 (facts : UniversityCarLoan)
  | ca6225v20233551 (facts : AnnualPurchaser)
  | ca6225v20233552 (facts : AnnualPurchaser)
  deriving Repr, ToJson, FromJson

def retailEngagementAndReceiptsPlan : RetailEngagementAndReceiptsQuestion → Plan RegionalEffect
  | .ca6203v20113132 x => dealerCollectionRows "CA:6203@RTC6203.20113132" .original x
  | .ca6203v2019345 x => dealerCollectionRows "CA:6203@RTC6203.2019345" .economic x
  | .ca6203v201954 x => dealerCollectionRows "CA:6203@RTC6203.201954" .alternative x
  | .ca6203x1 x => dealerFailureRows "6203.1" x
  | .ca6202 x => receiptReliefRows "6202" x
  | .ca6202x7 x => loanTaxRows "6202.7" x
  | .ca6225v20233551 x => buyerRegistrationRows "CA:6225@RTC6225.20233551" false x
  | .ca6225v20233552 x => buyerRegistrationRows "CA:6225@RTC6225.20233552" true x

abbrev retailEngagementAndReceiptsRule := readPlan retailEngagementAndReceiptsPlan
theorem retailEngagementAndReceipts_cases (key : String) (x : RetailEngagementAndReceiptsQuestion) (v : Judgments RegionalEffect) :
    resolve (retailEngagementAndReceiptsRule key) x = some v ↔ permits (retailEngagementAndReceiptsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
