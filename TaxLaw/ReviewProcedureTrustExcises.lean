import TaxLaw.ReviewProcedureCommon
import TaxLaw.RestrictedPlanTrade
import TaxLaw.KeyWorkersAndVesting
import TaxLaw.PlanSecuritiesLevies
import TaxLaw.BenefitFund

namespace TaxLaw.ReviewProcedure
open Lean BusinessCreditsLaw EmployeePlan
open California (Date)

/-- The statutory tests in force in 2025. A service provider is already
    disqualified independently of the stock, partnership and pay percentages. -/
def disqualificationTerms (x : PlanTrade) : Findings :=
  let c := initialTrade x
  match reviewPlanTrade x with
  | none => [showIf true (.missing "Reconcile transaction dates and fair values")]
  | some charge =>
    [showIf true (.finding "Fiduciary, employer, labor organization, provider, family or officer"
        (c.fiduciary || c.employeeOrganizationEmployerOrProvider || c.relatedFamilyOrOfficer)),
     showIf true (.finding "§4975(e)(2)(E) or (G) control of at least 50%" (c.employerOrRelatedControlBP ≥ 5000)),
     showIf true (.finding "§4975(e)(2)(H) or (I) stake or wages of at least 10%" (c.relatedShareWageOrVentureBP ≥ 1000)),
     showIf true (.finding "Disqualified before transaction exemptions" (disqualified c)),
     showIf true (.finding "Prohibited after exemptions" charge.prohibited),
     showIf true (.right "Treasury may lower the percentages by regulation after consultation and coordination with Labor")]

def disqualificationRule : ReviewEvidence.Rule := ReviewEvidence.rule disqualificationTerms (blockPlan 1001)

theorem service_provider_independent_of_percentage :
    let ordinary := {(blockPlan 1001).transaction with
      employeeOrganizationEmployerOrProvider := false,
      employerOrRelatedControlBP := 4999, relatedShareWageOrVentureBP := 999}
    disqualified (blockPlan 1001).transaction ∧ !disqualified ordinary ∧
    disqualified {ordinary with relatedShareWageOrVentureBP := 1000} ∧
    disqualified {ordinary with employerOrRelatedControlBP := 5000} := by decide +kernel

structure LaborContact where
  trade : PlanTrade
  treasuryFoundCollectionInJeopardy : Bool
  laborNotified : Option Date
  sameDayLaborContactPrecededMail : Bool
  laborConcludedReviewOn : Option Date
  opportunityToCorrectOrCommentOffered : Bool
  -- No statutory number of days. Relevant only without a completed review.
  reasonableOpportunityFinding : Option Bool
  investigationRequestedInWritingByLaborOrPBGC : Bool
  laborHasEvidenceOf1106Violation : Bool
  treasuryWaivedSecondTax : Bool
  deriving Repr, ToJson, FromJson

def laborProcedure (x : LaborContact) : Option Bool := do
  let sent ← x.trade.transaction.deficiencyMailed
  guard sent.valid
  if x.treasuryFoundCollectionInJeopardy then return true
  let first ← x.laborNotified
  guard (first.valid && first.stamp ≥ x.trade.transaction.day.stamp)
  let before (d : Date) := d.stamp < sent.stamp || (d == sent && x.sameDayLaborContactPrecededMail)
  if !before first || !x.opportunityToCorrectOrCommentOffered then return false
  if let some d := x.laborConcludedReviewOn then
    guard (d.valid && first.stamp ≤ d.stamp)
    if before d then return true
  x.reasonableOpportunityFinding

def coordinatedTax (x : LaborContact) :=
  (reviewPlanTrade x.trade).map fun c =>
    (c.firstCents, if x.treasuryWaivedSecondTax then 0 else c.secondCents)

def laborTerms (x : LaborContact) : Findings :=
  let pending := x.trade.transaction.deficiencyMailed.isNone
  [showIf true (.reference "ERISA §3003, 29 USC 1203(a)–(c)"),
   showIf (!x.treasuryFoundCollectionInJeopardy)
     (.duty "Before mailing the deficiency notice, notify Labor and give a reasonable opportunity to obtain correction or comment"),
   showIf (!pending) (match laborProcedure x with
     | none => .missing "Sequence of contact with Labor and facts establishing a reasonable opportunity"
     | some ok => .finding "Prior Labor procedure met or jeopardy exception applies" ok),
   showIf x.investigationRequestedInWritingByLaborOrPBGC (.duty "Treasury must arrange an investigation of the person named"),
   showIf x.laborHasEvidenceOf1106Violation (.duty "Labor must transmit the information to Treasury")] ++
  match coordinatedTax x with
  | none => [showIf true (.missing "Dated transaction and §4975 amounts")]
  | some (first,second) =>
    [showIf true (.units "2025 first-tier tax in cents" first),
     showIf true (.units "second-tier tax after §3003 waiver in cents" second)]

def reviewedNotice : LaborContact :=
  ⟨blockPlan 1001,false,some ⟨2025,2,1⟩,false,some ⟨2025,3,25⟩,true,none,false,false,false⟩
def laborRule : ReviewEvidence.Rule := ReviewEvidence.rule laborTerms reviewedNotice

theorem coordination_and_second_tier_waiver :
    laborProcedure reviewedNotice = some true ∧
    laborProcedure {reviewedNotice with laborNotified := some ⟨2025,4,4⟩} = some false ∧
    laborProcedure {reviewedNotice with laborConcludedReviewOn := none} = none ∧
    coordinatedTax reviewedNotice = some (450000,3200000) ∧
    coordinatedTax {reviewedNotice with treasuryWaivedSecondTax := true} = some (450000,0) :=
  by decide +kernel

inductive WelfareVehicle where
  | organization501c7or9or17 | taxableOrganization
  | employerAccount (coveredByRegulation : Bool)
  | insurerAccount (coveredByRegulation life264a1 noRenewalGuarantee
      onlyPermittedNonguaranteedRefunds receivedOrAccruedInPolicyYear : Bool)
  | other
  deriving Repr, ToJson, FromJson

def welfareVehicle : WelfareVehicle → Bool
  | .organization501c7or9or17 | .taxableOrganization => true
  | .employerAccount covered => covered
  | .insurerAccount covered life noRenewal refunds accrued =>
    covered && !life && !(noRenewal && refunds && accrued)
  | .other => false

structure WelfareAccount where
  fund : EmployeePlan.Fund
  vehicle : WelfareVehicle
  employerPlanForEmployeesOrBeneficiaries : Bool
  only83h404Or404ABenefits : Bool
  reserveTaken419Ac2NowOrEarlier : Bool
  keyYears : List RetirementLaw.KeyWorker
  wasKeyBefore2024 : Option Bool
  paidFromSeparateAccountCents : Nat
  recipientInProtected505bClass : Bool
  deriving Repr, ToJson, FromJson

def accountRequired (x : WelfareAccount) : Option Bool := do
  if !x.reserveTaken419Ac2NowOrEarlier || !within x.fund then return false
  if x.wasKeyBefore2024 == some true then return true
  let keys := x.keyYears.map RetirementLaw.keyWorker
  if keys.contains (some true) then return true
  guard (keys.all Option.isSome)
  guard ((x.keyYears.map (·.year)).contains 2025 && (x.keyYears.map (·.year)).contains 2024)
  x.wasKeyBefore2024

def welfareBill (x : WelfareAccount) : Option (Bool × Nat) := do
  let f := x.fund
  guard (f.employerCount > 0 && f.largestNormalContributionBP ≤ 10000 &&
    x.paidFromSeparateAccountCents ≤ f.postretireeMedicalOrLifeCents &&
    f.neverAllowedForReversionCents ≤ f.employerReversionCents)
  if !welfareVehicle x.vehicle || !x.employerPlanForEmployeesOrBeneficiaries ||
    x.only83h404Or404ABenefits then return (false,0)
  let needs ← accountRequired x
  let discrim := x.recipientInProtected505bClass && f.discriminatory505b && !f.collectiveGoodFaithFinding
  let exposed := f.postretireeMedicalOrLifeCents - (if discrim then 0 else x.paidFromSeparateAccountCents)
  let bill := employerTax {f with
    discriminatory505b := discrim
    keyAccountRequiredNotUsed := needs && exposed > 0
    postretireeMedicalOrLifeCents := exposed}
  return (needs,bill)

def welfareTerms (x : WelfareAccount) : Findings :=
  match welfareBill x with
  | none => [showIf true (.missing "Current and former key status, post-retirement payments and undeducted reserve amounts")]
  | some (separate,tax) =>
    [showIf separate (.duty "Maintain a separate account and pay this key employee's post-retirement medical and life benefits from it"),
     showIf true (.cents tax)]

def formerKeyFund : WelfareAccount :=
  ⟨funded true false,.organization501c7or9or17,true,false,true,
    [⟨2024,501,10000,false⟩,⟨2025,0,10000,false⟩],some false,0,true⟩
def welfareRule : ReviewEvidence.Rule := ReviewEvidence.rule welfareTerms formerKeyFund

theorem bargaining_does_not_remove_key_account :
    welfareBill formerKeyFund = some (true,1300000) ∧
    welfareBill {formerKeyFund with keyYears := [], wasKeyBefore2024 := some true} = some (true,1300000) ∧
    welfareBill {formerKeyFund with keyYears := [], wasKeyBefore2024 := some false} = none ∧
    welfareBill {formerKeyFund with paidFromSeparateAccountCents := 800000} = some (true,500000) ∧
    welfareBill {formerKeyFund with reserveTaken419Ac2NowOrEarlier := false} = some (false,300000) :=
  by decide +kernel

structure EmployerSecurity where
  employerOrGroupIssuer : Bool
  domesticC : Bool
  issuerHasReadilyTradableShares : Bool
  commonReadilyTradable : Bool
  anotherGroupCommonClassReadilyTradable : Bool
  votingAndDividendRightsAtGroupMaxima : Bool
  preferred : Bool
  noncallableOrConversionOpportunity : Bool
  convertibleAnyTimeAtReasonablePrice : Bool
  receivedBy401aDistributionOrEmployeeOption : Bool
  deriving Repr, ToJson, FromJson

/-- For convertible preferred, the common-stock tests refer to the
    underlying shares. §4978(e)(2) disregards the source restriction
    on a §664(g) qualified gratuitous transfer. -/
def qualifiedSaleShare (gift : Bool) (s : EmployerSecurity) :=
  let common := s.commonReadilyTradable ||
    (!s.anotherGroupCommonClassReadilyTradable && s.votingAndDividendRightsAtGroupMaxima)
  s.employerOrGroupIssuer && common &&
    (!s.preferred || (s.noncallableOrConversionOpportunity && s.convertibleAnyTimeAtReasonablePrice)) &&
    s.domesticC && !s.issuerHasReadilyTradableShares && (s.preferred || !s.commonReadilyTradable) &&
    (gift || !s.receivedBy401aDistributionOrEmployeeOption)

structure DescendantGrant where
  security : EmployerSecurity
  award : EmployeePlan.Award
  relatedSalesSecuritiesOrSubstituteUnits : Nat
  allDescendantsUnitsAcrossPeriod : List Nat
  -- Each measured class after §318 attribution. Include the preceding year
  -- ending at sale and allocation-day tests, by shares and by value.
  ownershipByClassBP : List Nat
  cooperativeFiledStatement : Bool
  deriving Repr, ToJson, FromJson

def allocatedGrant (x : DescendantGrant) : Option EmployeePlan.Award := do
  let a := x.award
  let count := x.allDescendantsUnitsAcrossPeriod.sum
  let total := x.relatedSalesSecuritiesOrSubstituteUnits
  let highest ← x.ownershipByClassBP.max?
  guard (a.sold.valid && a.allocated.valid && a.finalDebtAllocation.all Date.valid &&
    total > 0 && count ≤ total && highest ≤ 10000)
  return {a with
    securities1042OrSubstitutes := a.securities1042OrSubstitutes && qualifiedSaleShare false x.security
    descendantAllocationBP := (10000*count+total-1)/total
    maximumClassOwnershipBP := highest}

def grantTerms (x : DescendantGrant) : Findings :=
  match allocatedGrant x with
  | none => [showIf true (.missing "Dated allocation, class ownership and all lineal descendants' aggregate units")]
  | some a =>
    [showIf true (.finding "Qualified securities for §1042" (qualifiedSaleShare false x.security)),
     showIf true (.date (restrictedUntil a)),
     showIf true (.finding "§409(n) prohibited accrual or allocation" (violation a)),
     showIf (violation a) (.duty (if x.cooperativeFiledStatement then "Worker-owned cooperative pays"
       else "Sponsoring employer that filed the statement pays")),
     showIf true (.cents (50*deemedPaid a))]

def familyAllocation (last : Nat) : DescendantGrant :=
  ⟨⟨true,true,false,false,false,true,false,false,false,false⟩,
    (saleAndAward 714).review.independent1042Award,10000,[250,last],[500],false⟩
def grantRule : ReviewEvidence.Rule := ReviewEvidence.rule grantTerms (familyAllocation 251)

theorem aggregate_descendants_and_independent_owner_bar :
    (allocatedGrant (familyAllocation 250)).map deemedPaid = some 0 ∧
    (allocatedGrant (familyAllocation 251)).map deemedPaid = some 17000 ∧
    (allocatedGrant {familyAllocation 250 with ownershipByClassBP := [2501]}).map deemedPaid = some 17000 ∧
    qualifiedSaleShare true {(familyAllocation 250).security with receivedBy401aDistributionOrEmployeeOption := true} :=
  by decide +kernel

end TaxLaw.ReviewProcedure
