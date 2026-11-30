import TaxLaw.ReturnRecipients
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

inductive BenefitsOffice where
  | exchange | healthCareServices | managedRiskMedicalBoard | county | socialServices | edd | other
  deriving Repr, ToJson, FromJson, DecidableEq
inductive EligibilityPlan where
  | mediCal | healthyFamilies | infantsAndMothers | exchangeBenefitCreditSubsidyOrCostReduction
  | unemploymentBenefit | fosterYouthCredit | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure BenefitDisclosure where
  recipient : BenefitsOffice
  purpose : EligibilityPlan
  requested : Bool
  necessaryForEligibilityOrAdministration : Bool
  demographicData : Bool
  refundData : Bool
  returnOrInformationInFTBRecords : Bool
  agreementOrInterface : Bool
  neededToVerifyIncome : Bool
  costsIncurredCents : Nat
  receivedUnderSection : Bool
  proposesUnrelatedUseOrDisclosure : Bool
  deriving Repr, ToJson, FromJson
def healthDetermination (x : BenefitDisclosure) :=
  [.exchange,.healthCareServices,.managedRiskMedicalBoard,.county].contains x.recipient &&
    [.mediCal,.healthyFamilies,.infantsAndMothers,.exchangeBenefitCreditSubsidyOrCostReduction].contains x.purpose
def benefitChannel (x : BenefitDisclosure) := x.agreementOrInterface && x.returnOrInformationInFTBRecords
def healthDataAllowed (x : BenefitDisclosure) :=
  benefitChannel x && x.requested && healthDetermination x &&
    (x.necessaryForEligibilityOrAdministration || x.demographicData || x.refundData)
def fosterDataAllowed (x : BenefitDisclosure) :=
  benefitChannel x && x.recipient == .socialServices && x.purpose == .fosterYouthCredit && x.necessaryForEligibilityOrAdministration
def unemploymentDisclosure (x : BenefitDisclosure) :=
  benefitChannel x && x.recipient == .edd && x.purpose == .unemploymentBenefit && x.requested &&
    x.necessaryForEligibilityOrAdministration && x.neededToVerifyIncome
def benefitPurposeRows (src : String) (x : BenefitDisclosure) : Plan Effect :=
  let received := x.receivedUnderSection
  let ok := healthDataAllowed x
  let row := directRow
  let confidential := row received "Apply section 19542 confidentiality."
  let limit := row (received && x.proposesUnrelatedUseOrDisclosure) "Other use or disclosure prohibited, including by former personnel."
  ⟨src,match src with
    | "19551.4" =>
      [row (fosterDataAllowed x) "FTB may share through agreement or data interface with Social Services.",
       row (fosterDataAllowed x) "Only information necessary to verify eligibility or administer section 17052.2, including earnings and identity.",
       confidential,row received "Use or disclose solely for administration of the foster youth tax credit." ++ limit]
    | "19551.2" =>
      [row (unemploymentDisclosure x) "FTB must respond for EDD unemployment administration, including pandemic or disaster assistance.",
       row (unemploymentDisclosure x) "Limit to necessary income verification. May include earnings, identification, net profit or loss and self-employment." ++
         row (x.recipient == .edd && !x.neededToVerifyIncome) "Withhold material beyond the income verification limit."]
    | _ =>
      [row ok "FTB may supply this material to the requesting health benefits agency for eligibility determinations.",
       row ok "Limit disclosure to the enumerated categories.",
       row (ok && x.necessaryForEligibilityOrAdministration) "Necessary eligibility information may include wages, withholding, identity and credits.",
       row (ok && x.demographicData) "Taxpayer demographic information.",
       row (ok && x.refundData) "Taxpayer refund information.",
       row received "Apply Government Code section 100504(a)(8) and this article's penalties for unauthorized disclosure or use.",
       row true "Financial Privacy Act requirements continue for information held by a financial institution.",
       row true "Applicable privacy and security protections include HIPAA, the Information Practices Act and WIC section 14100.2.",
       row received "FTB may require reimbursement of costs incurred." ++ [clause received False (.cents x.costsIncurredCents)]]⟩
def benefitDisclosureCase (src : String) : BenefitDisclosure :=
  let agency := if src == "19551.4" then BenefitsOffice.socialServices else if src == "19551.2" then .edd else .county
  let use := if agency == .edd then EligibilityPlan.unemploymentBenefit else if agency == .county then .mediCal else .fosterYouthCredit
  ⟨agency,use,true,true,false,false,true,true,true,550,true,false⟩
theorem agency_purpose_and_scope :
    let q := benefitDisclosureCase "19551.2"
    unemploymentDisclosure q ∧ !unemploymentDisclosure {q with neededToVerifyIncome := false} ∧
    !healthDataAllowed q ∧ !fosterDataAllowed q ∧
    healthDataAllowed {(benefitDisclosureCase "19548.5") with necessaryForEligibilityOrAdministration := false, refundData := true} :=
  by decide +kernel

structure ExchangeNotification where
  exchangeAsRecipient : Bool
  returnInfo : DataSharing.Exchange
  otherRelatedIncomeReturnDataInRecords : Bool
  reportedJointReturn : Bool
  incurredDisclosureCents : Nat
  deriving Repr, ToJson, FromJson
def notificationData (src : String) (x : ExchangeNotification) :=
  x.exchangeAsRecipient && (if src == "19548.8" then DataSharing.fromFailure x.returnInfo
    else DataSharing.fromAuthorization x.returnInfo)
def notificationScope (src : String) (x : ExchangeNotification) :=
  if notificationData src x then (if src == "19548.8" then DataSharing.eight else DataSharing.four) else []
def noticeExchangeRows (src : String) (x : ExchangeNotification) : Plan Effect :=
  let r := x.returnInfo
  let ok := notificationData src x
  let failure := src == "19548.8"
  let fields := notificationScope src x
  let row := directRow
  let common := [
    row ok "FTB must disclose through agreement or data interface to the California Health Benefit Exchange for notification." ++
      row (ok && failure && x.otherRelatedIncomeReturnDataInRecords) "Include other related income-return information in FTB records under paragraph (1)." ++
      [clause (!r.allRecipientPurposeVersionPrivacyAndFieldFactsConfirmed) False (.review "Check other privacy, purpose and field limits.")],
    row ok (if failure then "Enumerated individual return fields for reporting or reconciliation failure."
      else "Narrower list for an authorization under section 18543.") ++
      row (ok && !r.requestedIndividualReturnFields.all fields.contains) "Withhold individual return fields beyond this section's list.",
    row ok (if x.reportedJointReturn then "Both spouse or partner names." else "Taxpayer name."),
    row ok "Full mailing address on return.",row ok "Number and ages of household dependents.",row ok "Gross income."]
  let extended := [
    row ok "Months of qualifying coverage of each section 61000 individual, spouse and dependent.",
    row ok "Penalty paid or owed.",row ok "Whether and which mandate or penalty exemptions were claimed.",
    row ok "Whether premium subsidy advances were reconciled with the subsidy granted."]
  ⟨src,common ++ (if failure then extended else []) ++
    [row ok "FTB may require cost reimbursement from the Exchange." ++ [clause ok False (.cents x.incurredDisclosureCents)]]⟩
def notificationExample : ExchangeNotification :=
  ⟨true,DataSharing.sharing true true .mandatePenalty,true,true,375⟩
theorem combined_request_separate_bases :
    (notificationScope "19548.8" notificationExample).contains .mandatePenalty ∧
    !(notificationScope "19548.9" notificationExample).contains .mandatePenalty ∧
    (notificationScope "19548.9" notificationExample).contains .grossIncome := by decide +kernel
end TaxLaw.StateProcedureLaw
