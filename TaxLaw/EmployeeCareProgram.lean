import TaxLaw.ServiceExpenseCredits

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw JointCondition
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def assistedCareRows (amended : Bool) (x : CareCostFacts) : CreditRows :=
  let f := x.currentFile
  let plan := f.employeeAssistance
  let p := plan.map Payment.plan
  let onsiteValue := onsite x.onsiteUsesAndValue x.regulationValue
  let facility := !x.onsiteUsesAndValue.isEmpty || x.regulationValue.isSome
  let assess := (taxCare f).toOption.map (·.benefits)
  let ok := assess.isSome && (!facility || onsiteValue ≤ ((assess.map (·.grossValue)).getD 0))
  let selected := ok && plan.isSome
  let approved := selected && assess.any (·.planForThisEmployee)
  let employee := plan.bind (fun a => a.plan.employees[a.employeeIndex]?)
  let high := assess.any (·.highlyPaid)
  let ownership := (assess.map (·.groupShare)).getD (0,0)
  let average := (assess.map (·.averageCrossProducts)).getD (0,0)
  let excluded := (assess.map (·.excluded)).getD 0
  let code := status f
  let paid := earnings code (persons false f) f.yearInOrder
  let married := code == .mfs || code == .mfj
  let lesser := if married then min paid.1 paid.2 else paid.1
  let next := x.amendment2026.bind (additionalCare 2026)
  let later := amended && next.isSome
  let early := x.prior2021.bind (additionalCare 2021)
  let rejects := fun (test : Service → Bool) => countWhen ok (f.entries.filter test).length
  let ownershipBP := (employee.map (·.maxShareBP1563DEExcept3COrParallelRulesForSelfSpouseDependent)).getD 0
  let self := x.employeeOwnsWholeBusiness || x.partnershipMember401c1
  [[money ok excluded,money later ((next.map (·.exclusion)).getD 0),
    note later "Separate 2026 exclusion follows the actual 2025 exclusion",
    requireReview (!ok) "Reconcile eligibility, service year, onsite valuation and plan records"],
   [money ok (assistanceCap 2025 code),money amended (assistanceCap 2026 code),
    note amended "Increased limit effective only for tax years beginning after 2025"],
   [money selected ((assess.map (·.taxable)).getD 0),note selected "Include excess in year of services even if paid later"],
   [note (singleForCare f.marital) "Treat as unmarried under §21(e)(3),(4)"],
   [money early.isSome ((x.prior2021.map (fun k => assistanceCap 2021 k.plan.effectiveFiling)).getD 0)],
   [money selected lesser],
   [money (selected && !married) paid.1],
   [money (selected && married) lesser],
   [money (selected && married) paid.1],
   [money (selected && married) paid.2],
   [note (selected && married) "Apply monthly student or disability deemed earnings"],
   [note true "Exclude related-provider amounts from eligible expenses"],
   [rejects (·.paidDependentSpouseOrParentOfChild)],
   [rejects (fun s => s.ownChildAgeAtEndOfServiceYear.any (· < 19))],
   [note approved "Separate written exclusive employee plan",
    note (approved && !high) "Non-highly compensated employees retain relief for statutory failures"],
   [note (p.any (·.contributionsNotDiscriminatoryApartFromUse)) "No discrimination in contributions or benefits"],
   [note (p.any (·.secretaryApprovedClassificationIgnoringExcludedEmployeesAndUse)) "Approved nondiscriminatory class"],
   [money selected ownership.1,money selected ownership.2,
    note (selected && 4*ownership.1 ≤ ownership.2) "No more than 25% for greater-than-five-percent owners and families"],
   [note plan.isSome "Funding optional"],
   [note (p.any (·.noticeAndTermsToEligible)) "Reasonable notice of availability and terms"],
   [note (p.any (·.writtenAnnualAmountsFurnishedByJanuary31OrAdjustedDeadline)) "Timely statement of previous year amounts"],
   [rateWhen selected 5500,
    note (selected && 100*average.1 ≥ 55*average.2) "Required benefit ratio across all plans met"],
   [money (p.any (·.disregardUnder25000ForAverage)) 25000,note plan.isSome "Exclude only below this compensation in permitted salary reductions"],
   [note plan.isSome "Classification and average tests omit permitted groups"],
   [note (employee.any (!·.age21AndYear410a3OrIncludible410b4)) "Excluded for age or service subject to §410(b)(4)"],
   [note (employee.any (·.outsideProgramAndBargainedGoodFaithUnit)) "Bargained unit excluded"],
   [note true "Determine service, income, ownership and information rules"],
   [money ok (costs false f).sum,note true "Qualifying §21(b)(2) services"],
   [money selected lesser,note selected "Earnings without employer assistance"],
   [note self "§401(c)(1) employee also included"],
   [note x.employeeOwnsWholeBusiness "Sole owner is own employer",
    note x.partnershipMember401c1 "Partnership is employer"],
   [rateWhen (selected && !self) ownershipBP,note selected "Corporate attribution under §1563(d),(e), excluding (e)(3)(C)"],
   [rateWhen (selected && self) ownershipBP,note self "Use parallel ownership rules"],
   [note plan.isSome "Utilization alone immaterial except owner share and average benefits"],
   [money selected excluded,note selected "No second deduction or credit for this amount"],
   [money facility onsiteValue,note facility "Employer-maintained onsite care"],
   [countWhen facility ((x.onsiteUsesAndValue.map Prod.fst).sum)],
   [money facility onsiteValue],
   [rejects (fun e => !infoAllowed e.identity)],
   [note (f.entries.any (fun s => s.identity.fullNameAndAddress && s.identity.correctNumber)) "Complete provider information"],
   [note (f.entries.any (fun s => s.identity.fullNameAndAddress && s.identity.recognized501c3AndExempt501a)) "Name and address of qualifying exempt provider"],
   [note (f.entries.any (·.identity.reasonableDueDiligenceEstablished)) "Due diligence established"]]

def gpoAssistedRows (x : CareCostFacts) :=
  gpoFamilyRows
    [0,0,0,1,1,1,2,2,3,3,4,4,5,5,5,6,7,8,9,10,10,11,11,
     12,13,14,14,14,15,15,16,16,17,17,18,18,19,19,20,20,21,21,21,22,22,23,
     23,24,25,26,26,27,27,28,28,29,29,30,30,31,31,31,32,32,33,33,34,34,35,
     35,36,37,38,38,39,40,41]
    (assistedCareRows false x)

inductive CareExpenseIssue where
  | serviceCredit (q : CareCostFacts)
  | earlierService (q : CareCostFacts)
  | employeeAssistance (q : CareCostFacts)
  | earlierAssistance (q : CareCostFacts)
  deriving Repr, ToJson, FromJson

def careExpensePlan : CareExpenseIssue → Plan CreditEffect
  | .serviceCredit q => ⟨"US:21",fullCareRows true q⟩
  | .earlierService q => ⟨"US:21@GPO2024",earlierCareRows q⟩
  | .employeeAssistance q => ⟨"US:129",assistedCareRows true q⟩
  | .earlierAssistance q => ⟨"US:129@GPO2024",gpoAssistedRows q⟩

abbrev careSpendingRule := readPlan careExpensePlan

theorem careSpending_cases (k : String) (x : CareExpenseIssue) (v : Judgments CreditEffect) :
    resolve (careSpendingRule k) x = some v ↔ permits (careSpendingRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
