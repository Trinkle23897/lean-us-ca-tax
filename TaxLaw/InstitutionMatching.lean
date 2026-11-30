import TaxLaw.FranchiseRightsAdministration
import TaxLaw.RecordedDebt
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive MatchInstitutionType where
  | depository1813c | affiliated1813u | creditUnion1752 | affiliated1786r
  | benefitInsuranceSafeDepositFundOrSimilar (authorized : Bool)
  | other
  deriving Repr, DecidableEq, ToJson, FromJson
def institutionGroup : MatchInstitutionType → Nat
  | .depository1813c => 1 | .affiliated1813u => 2
  | .creditUnion1752 | .affiliated1786r => 3
  | .benefitInsuranceSafeDepositFundOrSimilar true => 4
  | _ => 0
inductive MatchAccountType where
  | demand | share | shareDraft | checking | negotiableOrder | savings | timeDeposit | moneyMarketMutual | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive DebtForMatch where
  | board (partBeginsAt : Nat)
  | edd (underUICOrReferred : Bool)
  | ftbIncomeFranchiseOrReferral (partBeginsAt : Nat)
  | other
  deriving Repr, ToJson, FromJson
def debtorAgency : DebtForMatch → Nat
  | .board _ => 1 | .edd _ => 2
  | .ftbIncomeFranchiseOrReferral n => if [10701,17001,18401,23001].contains n then 3 else 0
  | .other => 0
def collectionPurposeListed : DebtForMatch → Bool
  | .board n => [6001,7200,7251,7280,8601,9401,11201,30001,32001,38101,40001,41001,
                 43001,44000,45001,46001,50101,55001,60001].contains n
  | .edd ok => ok
  | origin => debtorAgency origin == 3
structure MatchedAccount where
  exchangeDate : Date
  origin : DebtForMatch
  unpaidDueCents : Nat
  demandDate : Option Date
  timelyUnderLawfulInstallmentAgreement : Bool
  account : MatchAccountType
  sameName : Bool
  sameTaxpayerNumber : Bool
  deriving Repr, ToJson, FromJson
def systemOperativeOn : Date := ⟨2011,7,22⟩
def delinquentMatch (q : MatchedAccount) :=
  let agency := debtorAgency q.origin
  q.exchangeDate.valid && q.exchangeDate.stamp ≥ systemOperativeOn.stamp &&
    agency != 0 && q.unpaidDueCents > 0 && !q.timelyUnderLawfulInstallmentAgreement &&
    (agency == 2 || q.demandDate.any (fun d => d.valid && q.exchangeDate.stamp > (DueProcess.days 30 d).stamp))
def matchedDebtor (q : MatchedAccount) :=
  delinquentMatch q && q.account != .other && q.sameName && q.sameTaxpayerNumber
structure InstitutionParticipant where
  category : MatchInstitutionType
  businessInCalifornia : Bool
  ableProcess : Bool
  ableRetainProcessor : Bool
  insufficientRevenueFinding : Bool
  ftbGrantedExemption : Bool
  writtenSupervisoryCapitalNotice325_103Or702_102 : Bool
  currentSuspensionFromFTB : Bool
  deriving Repr, ToJson, FromJson
def participating (q : InstitutionParticipant) :=
  institutionGroup q.category != 0 && q.businessInCalifornia &&
    !(q.insufficientRevenueFinding && q.ftbGrantedExemption) &&
    !(q.writtenSupervisoryCapitalNotice325_103Or702_102 && q.currentSuspensionFromFTB)
structure RecordExchangeCosts where
  invoiceReceived : Bool
  incurredStartupCents : Nat
  alreadyReimbursedStartupCents : Nat
  matchingCostsThisQuarterCents : Nat
  alreadyReimbursedQuarterCents : Nat
  omittedRecordsThisFailure : Nat
  willful : Bool
  reasonableCauseAccepted : Bool
  assessedEarlierThisCalendarYearDollars : Nat
  ftbNoticeAndDemand : Bool
  attributableFTBExpensesCents : Nat
  deriving Repr, ToJson, FromJson
def exchangeReimbursements (x : RecordExchangeCosts) :=
  if !x.invoiceReceived then (0,0) else
    (min 250000 x.incurredStartupCents - x.alreadyReimbursedStartupCents,
     min 25000 x.matchingCostsThisQuarterCents - x.alreadyReimbursedQuarterCents)
def institutionRecordPenalty (x : RecordExchangeCosts) :=
  min (DueProcess.recordsPenalty x.omittedRecordsThisFailure x.willful x.reasonableCauseAccepted)
      (100000 - x.assessedEarlierThisCalendarYearDollars)
theorem institution_year_limit (x : RecordExchangeCosts) (h : x.assessedEarlierThisCalendarYearDollars ≤ 100000) :
    institutionRecordPenalty x + x.assessedEarlierThisCalendarYearDollars ≤ 100000 := by
  unfold institutionRecordPenalty
  omega
structure FinancialRecordExchange where
  participant : InstitutionParticipant
  account : MatchedAccount
  totalEligibleRecords : Nat
  priorFileRecords : Option Nat
  thisFileRecords : Nat
  suppliedByAgency : Bool
  informationProvidedUnderSystem : Bool
  useForCollectionOfThisDebt : Bool
  debtDelinquentForCollection : Bool
  addressOnly : Bool
  customerDisclosureRequiredByOtherLaw : Bool
  furnishedAsRequired : Bool
  withheldCustomerDisclosure : Bool
  otherGoodFaithComplianceAction : Bool
  costs : RecordExchangeCosts
  deriving Repr, ToJson, FromJson
def exchangeFileLimit (x : FinancialRecordExchange) :=
  min x.totalEligibleRecords (600000 + x.priorFileRecords.getD 0)
def useForListedCollection (x : FinancialRecordExchange) :=
  x.useForCollectionOfThisDebt && x.debtDelinquentForCollection &&
    x.account.unpaidDueCents > 0 && collectionPurposeListed x.account.origin
def prohibitedMatchUse (x : FinancialRecordExchange) :=
  x.informationProvidedUnderSystem && !x.addressOnly && !useForListedCollection x
def exchangeExample : FinancialRecordExchange :=
  ⟨⟨.creditUnion1752,true,true,false,false,false,false,false⟩,
    ⟨⟨2025,6,30⟩,.board 6001,10100,some ⟨2025,5,30⟩,false,.checking,true,true⟩,
    1500000,some 400000,1000000,true,true,true,true,false,false,true,true,false,
    ⟨true,450000,50000,35000,1000,7,true,false,99800,true,9200⟩⟩
set_option maxRecDepth 5000 in
theorem financial_match_periods :
    let q := exchangeExample.account
    California.Statute.plusDays 120 ⟨2011,3,24⟩ = systemOperativeOn ∧ matchedDebtor q ∧
    !delinquentMatch {q with exchangeDate := ⟨2025,6,29⟩} ∧
    delinquentMatch {q with origin := .edd true,demandDate := none} ∧
    !matchedDebtor {q with sameTaxpayerNumber := false} ∧
    !delinquentMatch {q with timelyUnderLawfulInstallmentAgreement := true} := by decide +kernel
theorem reimbursement_and_record_limits :
    let x := exchangeExample
    exchangeFileLimit x = 1000000 ∧ exchangeFileLimit {x with priorFileRecords := none} = 600000 ∧
    exchangeReimbursements x.costs = (200000,24000) ∧ institutionRecordPenalty x.costs = 200 ∧
    prohibitedMatchUse {x with useForCollectionOfThisDebt := false} ∧
    !prohibitedMatchUse {x with useForCollectionOfThisDebt := false, addressOnly := true} := by decide +kernel
end TaxLaw.StateProcedureLaw
