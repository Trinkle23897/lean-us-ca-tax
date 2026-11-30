import TaxLaw.MandateYear2025

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def essentialPolicyRows (m : PolicyMonth) (valid : Bool) : TradeRows :=
  let typ := fun t : EssentialPolicy => traceIf (valid && m.policy==t) "Specified policy"
  let employer := [EssentialPolicy.publicEmployer,.privateEmployer,.grandfatheredGroup].contains m.policy
  let government := [EssentialPolicy.medicareA,.medicaid,.chip,.armed,.veterans,.peaceCorps,.nonappropriated].contains m.policy
  let job := traceIf (valid && employer) "Employer plan"
  let covered := traceIf (valid && m.essential) "Minimum essential coverage"
  [[covered],[covered],[traceIf (valid && government) "Government program"],
   [typ .medicareA],[typ .medicaid],[typ .chip],[typ .armed],[typ .veterans],
   [typ .peaceCorps],[typ .nonappropriated],[job],[typ .individual],[typ .grandfathered,typ .grandfatheredGroup],
   [typ .recognizedOther],[job],[typ .publicEmployer],[typ .privateEmployer],[typ .grandfatheredGroup],
   [traceIf (valid && !m.essential && m.policy != .uninsured) "Excepted benefits only"],
   [typ .onlyExcepted1],[typ .onlyExcepted234],
   [traceIf (valid && (m.eligible911 || m.bonaFidePossessionResident)) "Deemed covered"],
   [traceIf (valid && m.eligible911) "Qualifying 911 period"],
   [traceIf (valid && m.bonaFidePossessionResident) "Possession resident"],
   [checkIf valid "ACA policy classification"]]

def mandateRows (x : InsuranceFamily) : TradeRows :=
  let ix := x.inspectPerson
  let j := x.inspectMonth
  let person := x.members[ix]?
  let policy := person.bind (fun p => p.months[j-1]?)
  let m := policy.getD {policy := .uninsured}
  let h := x.caReturn.beforeOtherCharges.base.household
  let r := coveredReturns x
  let valid := r.isSome && policy.isSome && j>0
  let gap := r.bind (fun c => c.federalGapsBeforeIncomeExemption[ix]?)
  let household := (r.map (·.householdMAGI)).getD 0
  let income := (household + x.federalCostsIncludeExcludableSalaryReduction).toNat
  let applied := valid && m.applicable
  let taxable := applied && gap.any (·.penaltyMonths.contains j) && !(r.any (·.exemptForIncome))
  let monthly := valueIf taxable 0
  let zero := valueIf valid 0
  let total := valueIf valid ((r.map (·.both.usMandate)).getD 0 : Nat)
  let dependent := valid && ix≥1+h.spouse.toList.length
  let included := (x.members.filterMap (·.dependentMAGIIfRequired))
  let child := gap.any (fun g => g.firstAdult>j)
  let required := person.bind (·.dependentMAGIIfRequired)
  let app := traceIf applied "Subject individual"
  let church := m.religious==.recognizedExemption
  let healing := m.religious==.certifiedReligiousHealing true
  let ministry := m.ministryMember
  let religious := traceIf (valid && healing) "Certified religious healing exemption"
  let test := fun (p : SharingMinistry → Bool) => traceIf (valid && ministry.any p) "Ministry element met"
  let share := traceIf (valid && ministry.any (·.qualifies)) "Qualified sharing ministry"
  let amount := (m.requiredContribution.map (·.cost)).getD 0
  let employee := match m.requiredContribution with | some (.employee _) => true | _ => false
  let family := match m.requiredContribution with | some (.eligibleFamily _) => true | _ => false
  let exchange := match m.requiredContribution with | some (.marketplace ..) => true | _ => false
  let free := gap.bind (·.firstGapMonthsExempted)
  let short := traceIf (valid && free.any (fun z => z.1≤j && j≤z.2)) "First short gap"
  let exemption := traceIf (applied && !taxable && !m.essential) "Statutory exemption"
  let barred := traceIf valid "Collection remedy barred for penalty"
  [[app,traceIf (valid && m.essential) "Covered"],[monthly],[total],[monthly],
   [traceIf dependent "Taxpayer responsible"],[traceIf (valid && h.filing==.mfj) "Joint and several"],
   [total],[monthly],[checkIf taxable "National bronze ceiling cannot increase penalty"],
   [monthly],[zero],[zero],[zero],[valueIf valid (household.toNat-x.federalThreshold6012 : Nat)],
   [ratioIf false 1 100],[ratioIf false 2 100],[ratioIf valid 0 100],[zero],[zero],
   [valueIf false 95,valueIf false 325],[ratioIf (valid && child) 0 2],
   [countIf valid x.members.length],[countIf valid x.members.length],[valueIf valid household],
   [valueIf valid ((r.map (·.federalOwnMAGI)).getD 0)],[valueIf valid included.sum],
   [countIf dependent ix],[valueIf (dependent && required.isSome) (required.getD 0)],
   [valueIf valid ((r.map (·.federalOwnMAGI)).getD 0)],[valueIf valid x.federal911Excluded],
   [valueIf valid x.federalTaxFreeInterest],[app],[app],[traceIf (valid && (church || healing)) "Certified sect"],
   [traceIf (valid && church) "Recognized sect"],[religious],[checkIf healing "Exclude routine services from attestation"],
   [religious],[share],[share],[test (·.exempt501c3)],[test (·.sharedBeliefsAndCostsWithoutStateLimits)],
   [test (·.retainsSickMembers)],[test (·.continuousSince19991231)],[test (·.independentAnnualPublicAudit)],
   [traceIf (valid && !m.citizenNationalOrLawfullyPresent) "Outside 2025 class"],
   [traceIf (valid && m.incarceratedAfterDisposition) "Incarcerated"],[exemption],
   [valueIf (applied && m.cannotAfford income) amount],[valueIf (applied && m.requiredContribution.isSome) amount],
   [valueIf (applied && employee) amount],[valueIf (applied && exchange) amount],[valueIf (applied && family) amount],
   [ratioIf valid 728 10000],[valueIf (valid && r.any (·.exemptForIncome)) x.federalThreshold6012],
   [traceIf (valid && m.tribalMember) "Tribal member"],[short],[short],
   [countIf valid ((person.map (·.priorMissingMonths)).getD 0)],
   [traceIf taxable "Outside short-gap exception"],[short],[checkIf valid "Cross-year carry under 1.5000A-3(j)"],
   [traceIf (valid && m.hhsHardship) "Hardship determination"]] ++ essentialPolicyRows m valid ++
   [[total],[barred],[barred],[barred],[barred],[barred]]

def essentialReturnsRule (k : String) (x : InsuranceFamily) : Option (Resolution InsurancePayment) := do
  guard (["US:5000A"].contains k)
  let r ← coveredReturns x
  return .onlyWhen true r r

theorem essentialReturns_exact (k : String) (x : InsuranceFamily) (r : InsurancePayment) :
    resolve (essentialReturnsRule k) x = some r ↔ permits (essentialReturnsRule k) x r :=
  prescribed_effect _ _ _

inductive FamilyCoverageQuestion where
  | household (facts : InsuranceFamily)
  deriving Repr, ToJson, FromJson

def essentialCarePlan : FamilyCoverageQuestion → Plan TradeEffect
  | .household x => ⟨"US:5000A",mandateRows x⟩

abbrev essentialCareRule := readPlan essentialCarePlan
theorem essentialCare_cases (k : String) (x : FamilyCoverageQuestion) (v : Judgments TradeEffect) :
    resolve (essentialCareRule k) x = some v ↔ permits (essentialCareRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
