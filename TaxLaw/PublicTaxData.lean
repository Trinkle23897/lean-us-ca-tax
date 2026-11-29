import TaxLaw.LocalRecordAccess
namespace TaxLaw.DataSharing
open SourceReading Procedure Merchants Lean
structure Application where
  exemption23701AnyYear : Bool
  documentSubjectToPublicInspection : Bool
  informationInSupportingPapers : Bool
  qualifiesSensitiveOrganizationMaterial : Bool
  organizationRequestsWithholding : Bool
  boardFindsAdverseImpactOnOrganization : Bool
  boardFindsDefenseHarm : Bool
def prevent (p : Application) :=
 p.informationInSupportingPapers && (p.boardFindsDefenseHarm ||
 (p.qualifiesSensitiveOrganizationMaterial && p.organizationRequestsWithholding && p.boardFindsAdverseImpactOnOrganization))
def publiclyInspectable (p : Application) :=
 p.exemption23701AnyYear && p.documentSubjectToPublicInspection && !prevent p
theorem unconditional_defense (p : Application)
  (h : p.informationInSupportingPapers) (k : p.boardFindsDefenseHarm) :
  publiclyInspectable p = false := by simp [publiclyInspectable,prevent,h,k]

def highIncome (agi : Int) (preferences expense investment : Nat) :=
  agi+ (preferences:Int) - (↑(min expense investment) : Int)
theorem bounded_expense (a : Int) (p x m : Nat) (h : m ≤ x) :
    highIncome a p x m = highIncome a p m m := by simp [highIncome,Nat.min_eq_right h]
def delinquencyDisclosure (recipient : String) :=
  direct (fun facts : Bool × Bool => facts.1 && facts.2)
   (fun (_on500List,_properAgencyForSpecifiedPurpose) =>
     (recipient,["name","SSN or taxpayer ID","last known address"]))
def purposeLimits : Article "CA:19552" :=
  ⟨direct (fun q : Bool × Bool => !q.1 && !q.2)
   (fun (_otherwiseAuthorizedHere,_recipientLawAdministration) => "Use not permitted. Unwarranted use or disclosure is a misdemeanor.")⟩
def contributionReport : Article "CA:19560" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
   let (qualifiedContributionYear,disclosesTaxpayerReturnInfo,consent37034) := q
   qualifiedContributionYear && (!disclosesTaxpayerReturnInfo || consent37034))⟩
def financialMatch : Article "CA:19560.5" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
  (fun (_matching19266,_designatedInstitutionOrAgent) => "Names and tax identifiers only. Other uses prohibited.")⟩
def copyCosts : Article "CA:19561" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
   let (handling,copying,postage) := q
   (handling+copying+postage,"Costs included if charging for own returns. Reimbursement under 19605."))⟩
def governmentCosts : Article "CA:19562" :=
  ⟨direct (fun q : Bool × Nat => q.1)
    (fun (_authorizedGovernmentAccess,reasonableServiceCost) => ("Optional charge",reasonableServiceCost))⟩
def statistics : Article "CA:19563" :=
  ⟨onFacts (fun q : Bool × Bool =>
   let (statisticsPreventingIdentification,deductibleCorporateDividendPercentage) := q
   statisticsPreventingIdentification || deductibleCorporateDividendPercentage)⟩
def highNonpayers : Article "CA:19564" :=
  ⟨onFacts (fun q : Int × Nat × Nat × Nat × Nat =>
    let (agi,excludedOrDeductedPreferences,investmentExpense,investment,afterCreditsDue) := q
    let total := highIncome agi excludedOrDeductedPreferences investmentExpense investment
    (total, total > 200000 && afterCreditsDue==0))⟩
def exemptApplication : Article "CA:19565" :=
  ⟨onFacts publiclyInspectable⟩
def otherCollections : Article "CA:19566" :=
  ⟨direct (fun dataForIncomeActs : Bool => dataForIncomeActs)
     (fun _ => "May use to administer 10878 and collection article starting at 19280.")⟩
def calSavers : Article "CA:19567" :=
  ⟨direct (fun p : Bool × Bool => p.1 || p.2)
   (fun (_listedCollection,_coveredPenaltyAppeals) => "May disclose to CalSavers Board to facilitate this purpose.")⟩
def individualRecords : Article "CA:19570" :=
  ⟨direct (fun determinationOfSpecifiedActualOrPossibleLiability : Bool => determinationOfSpecifiedActualOrPossibleLiability)
   (fun _ => "Civil Code 1798.35-.37 and Article 9 inapplicable.")⟩
def licenseDebt : Article "CA:19571" :=
  ⟨delinquencyDisclosure "Licensing entities BPC 494.5"⟩
def contracts : Article "CA:19572" :=
  ⟨delinquencyDisclosure "State agencies PCC 10295.4"⟩
end TaxLaw.DataSharing
