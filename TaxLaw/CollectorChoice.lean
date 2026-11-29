import TaxLaw.CollectionLien
namespace TaxLaw.Merchants
open SourceReading Procedure
structure Seizure where
  delinquent : Date
  seized : Date
  belongsToDebtor : Bool
  salesTax : Bool
  isNonExemptRetailerProperty : Bool
def forcedSale : Article "CA:6796" :=
  ⟨direct (fun x : Seizure => withinMonths x.delinquent 36 x.seized && x.belongsToDebtor &&
       (!x.salesTax || x.isNonExemptRetailerProperty))
    (fun _ => "May seize and publicly auction sufficient property for debt, interest, penalties and costs")⟩
structure Scheduled where
  saleDay : Nat
  latestProperWrittenServiceOnDebtorAndAllRecordInterests : Nat
  published6063InCorrectPlace : Bool
  bothPublicAndPropertyPosted : Bool
  fullStatutoryContents : Bool
def announced : Article "CA:6797" :=
  ⟨onFacts (fun x : Scheduled => x.saleDay ≥ x.latestProperWrittenServiceOnDebtorAndAllRecordInterests+20 &&
       x.published6063InCorrectPlace && x.bothPublicAndPropertyPosted && x.fullStatutoryContents)⟩
def instrument (realProperty : Bool) := if realProperty then "deed" else "bill of sale"
def title : Article "CA:6798" :=
  ⟨direct (fun soldByLawAndNotice_real : Bool × Bool => soldByLawAndNotice_real.1)
    (fun q => (instrument q.2,"Deliver to buyer vesting debtor's interest. Unsold may be left at debtor risk."))⟩
structure Surplus where
  proceeds : Nat
  allDue : Nat
  interestOrLienNotifiedBeforeSale : Bool
  receiptUnavailable : Bool
inductive Recipient where
  | pendingCourt | controllerAsTrustee | debtorAgainstReceipt
  deriving DecidableEq
def surplusTo (s : Surplus) : Recipient :=
  if s.interestOrLienNotifiedBeforeSale then .pendingCourt
  else if s.receiptUnavailable then .controllerAsTrustee else .debtorAgainstReceipt
def moneyBack : Article "CA:6799" :=
  ⟨direct (fun s : Surplus => s.proceeds > s.allDue) (fun s => (s.proceeds-s.allDue,surplusTo s))⟩
theorem senior_claim (s : Surplus) :
    surplusTo s = .pendingCourt ↔ s.interestOrLienNotifiedBeforeSale := by unfold surplusTo; grind

def controllerRecords : Article "CA:6826" :=
  ⟨onFacts (fun collected : List Nat => (collected.sum,"Board report and Controller record"))⟩
def cumulative : Article "CA:6827" :=
  ⟨onFacts (fun selectedAndOtherAvailableRemedies : String × List String =>
    selectedAndOtherAvailableRemedies.2)⟩
def privateAgent : Article "CA:6830" :=
  ⟨direct (fun privateOutsideServices_approval_fee : Bool × Bool × Nat => privateOutsideServices_approval_fee.1)
    (fun q => ("May contract. Supply necessary information. Litigation in board name on approval. Compensation addable.",
      q.2.1,q.2.2))⟩
def businessAssets : Article "CA:6831" :=
  ⟨onFacts (fun atApplicationWrittenAgreement_allAssetsPartnershipName : Bool × Bool =>
    !(atApplicationWrittenAgreement_allAssetsPartnershipName.1 && atApplicationWrittenAgreement_allAssetsPartnershipName.2))⟩
def informInstallments : Article "CA:6832.6" :=
  ⟨direct (fun art3or6405 : Bool × Bool => art3or6405.1 || art3or6405.2)
    (fun _ => "Simultaneously mail purchaser plain-language §6832 authority with return or determination or redetermination")⟩
def collectCost : Article "CA:6833" := ⟨asRule Procedure.fee⟩
structure Exchange where
  irsOrStateWithSimilarTax : Bool
  netDisplacement6835c : Bool
  boardAllowsLitigation : Bool
  agreementUnder6835 : Bool
  referredUnderReciprocity : Bool
  writtenNotice : Bool
def delegation : Article "CA:6835" :=
  ⟨direct (fun x : Exchange => x.irsOrStateWithSimilarTax && !x.netDisplacement6835c)
      (fun x => ("May contract to collect delinquent debt",x.boardAllowsLitigation))⟩
def reciprocal : Article "CA:6850" :=
  ⟨direct (fun x : Exchange => x.irsOrStateWithSimilarTax && x.agreementUnder6835)
    (fun x => ("May reciprocate. Upon written notice collect referred debt as final. No local or state sales or use tax credit.",
               x.referredUnderReciprocity && x.writtenNotice,0))⟩
end TaxLaw.Merchants
