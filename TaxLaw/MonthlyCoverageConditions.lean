import TaxLaw.HistoricalHealthClaim

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

def pbgcStatus (s : CoverageEntitlement) :=
  match s with | .pbgc _ => true | _ => false
def divorceStatus (s : CoverageEntitlement) :=
  match s with | .formerSpouse _ => true | _ => false
def spouseAfterDeath (s : CoverageEntitlement) :=
  match s with | .survivingSpouse _ => true | _ => false
def survivorStatus (s : CoverageEntitlement) :=
  match s with | .survivorOrTheirClaimant _ => true | _ => false

def coveragePeopleRows (y : CoverageYear) : CreditRows :=
  let known := coverageKnown y
  let ok := known && y.year ≤ 2021
  let months := qualifyingMonths y
  let all := y.months
  let family := months.flatMap (fun m => m.family.filter (allowedMember m y.bothEligibleMfs))
  let count := fun (p : HctcMonth → Bool) => [countWhen ok (months.filter p).length]
  let who := fun (s : CoverageEntitlement) => count (·.status == s)
  let person := fun (r : FamilyRole) =>
    [money ok ((family.filter (·.relation == r)).map (fun f => policyPaid f.coverage)).sum]
  let alt := count (fun m => coveredByAlternative m.status)
  let pbgc := count (fun m => pbgcStatus m.status)
  let taa := count (fun m => coveredByTrade m.status)
  [[money known (fullHctc y),requireReview (!known) "Verify annual elections, monthly household status, coverage and credited premiums."],
   [note ok "Calendar months beginning in the taxable year."],
   [countWhen ok months.length],
   count (·.first.day == 1),
   count (fun m => subsidyStatus m.status m.first),
   count (·.coveredAndPremiumPaid),
   count (fun m => !otherSubsidy m.coverage && !m.coverage.entitledMedicareAOrInB),
   count (fun m => !m.imprisoned),
   [money (y.year > 2021) 0,note ok "Only coverage months before January 1, 2022."],
   count (·.qualifyingSpouseOnJointReturn),
   [note ok "Eligibility by monthly status."],
   count (fun m => subsidyStatus m.status m.first),
   taa,alt,pbgc,
   [clause True True (.instruction "Earlier trade-recipient definition superseded for the coverage years assessed here.")],
   taa,
   who .tradeAllowance,who .breakInTraining,who .unemploymentWithoutDisqualifiers,who .tradeGraceMonth,
   alt,
   who .alternativeWorker,who .alternativeWorker,who .alternativeGraceMonth,
   pbgc,pbgc,
   [note (ok && all.any (fun m => pbgcStatus m.status)) "PBGC must pay some of the pension for the month."],
   [note ok "Identify each qualifying family member separately."],
   [money ok (family.map (fun f => policyPaid f.coverage)).sum],
   person .spouse,person .dependent,
   [countWhen ok (family.filter (fun f => otherSubsidy f.coverage || f.coverage.entitledMedicareAOrInB)).length,
    note ok "Other specified coverage removes that person's premium."],
   person .custodialChild]

def policyRows (y : CoverageYear) : CreditRows :=
  let ok := coverageKnown y && y.year ≤ 2021
  let c := y.months.flatMap (fun m => m.coverage :: m.family.map HctcPerson.coverage)
  let tally := fun (p : HistoricCoverage → Bool) => [countWhen ok (c.filter p).length]
  let policy := fun (p : HctcPlan) =>
    tally (fun a => a.policy.plan == p && qualifiedHistoricPlan a.policy)
  let required := fun (p : HistoricPolicy → Bool) =>
    tally (fun a => requiresState a.policy.plan && p a.policy)
  [[note ok "Counts of person-months by plan and condition before the election filter."],
   tally (fun a => qualifiedHistoricPlan a.policy),
   policy .cobra,policy .continuation,policy .riskPool,policy .stateEmployee,policy .comparableToState,
   tally (fun a => partnerArrangement a.policy.plan),
   policy .publicGroup,policy .issuer,policy .administrator,policy .employer,
   policy .privateSector,policy .onlyStateFunded,policy .spouseGroup,policy .individualOffExchange,policy .bankruptcyVeba,
   required stateSafeguards,required (·.guaranteedEnrollment),required (·.noPreexistingLimits),
   required (·.comparablePremium),required (·.similarBenefits),
   [note ok "Determine enrollment and protection rights under the three-month creditable-coverage rule."],
   [countWhen ok ((qualifyingMonths y).filter (·.previousCreditableMonths ≥ 3)).length],
   [note ok "Apply protections to that individual's qualifying family."],
   tally (fun a => a.policy.fsaOrSimilar || a.policy.almostAllExcepted),
   tally (·.policy.fsaOrSimilar),tally (·.policy.almostAllExcepted),
   tally (fun a => otherSubsidy a || a.entitledMedicareAOrInB),
   tally (·.employerCoveredShareBps ≥ 5000),tally alternateBlock,
   tally (fun a => a.alternativeRecipient && a.qualifiedNonexcludedOfferedShareBps ≥ 5000),
   tally (fun a => a.alternativeRecipient && (a.otherNonexcludedHeldPlanSubsidized ||
      (alternativeEmployerTest a.policy.plan && a.employerCoveredShareBps > 0))),
   [note ok "Count §125 substitutes for cash benefits as employer payments."],
   tally (fun a => a.entitledMedicareAOrInB || a.medicaidOrChipExcluding1928),
   tally (·.entitledMedicareAOrInB),
   [countWhen ok (c.filter (·.medicaidOrChipExcluding1928)).length,note ok "Exclude the §1928 program."],
   tally (fun a => a.federalEmployeesHealth || a.militaryBenefits),
   tally (·.federalEmployeesHealth),tally (·.militaryBenefits)]

def hctcAdjustmentRows (y : CoverageYear) : CreditRows :=
  let ok := coverageKnown y && y.year ≤ 2021
  let live := qualifyingMonths y
  let separate := ok && y.bothEligibleMfs
  let coordination := ok && (y.advances7527 > 0 || !live.isEmpty)
  let has := fun (p : CoverageEntitlement → Bool) => ok && live.any (fun m => p m.status)
  let say := fun (b : Bool) (s : String) => [note b s]
  [[money ok (hctcRefund y),note ok "Positive HCTC balance before joint Form 8962 reconciliation."],
   [money ok (netPremium y),note ok "Remove amounts taken into account from §§162(l) and 213 deductions."],
   say ok "Exclude Archer MSA and HSA distributions.",
   [money y.dependentOfAnother 0],
   say separate "Spouse excluded under the dual-eligible separate-return rule.",
   say separate "Married at year-end.",say separate "Both spouses eligible during the year.",
   say separate "Separate return.",
   say ok "Apply §21(e)(3)-(4) rules on married status.",
   say ok "Allocate policy costs covering nonqualifying individuals under the §213(d)(6) rule.",
   say ok "Treat eligible payments as made on the first day of the month.",
   [money ok y.advances7527],
   [money ok (netPremium y)],
   [countWhen ok (y.months.filter (·.coverage.rescuePremiumAssistance)).length,
    note ok "Exclude recipients of ARPA COBRA assistance, including family members."],
   [countWhen ok (live.filter medicareFamilyMonth).length,
    note ok "Only qualifying family premiums count during the Medicare continuation."],
   [countWhen (has divorceStatus) 24],
   say (has spouseAfterDeath || has survivorStatus) "Post-death continuation.",
   [countWhen (has spouseAfterDeath) 24,note (has spouseAfterDeath) "Only pre-event family members."],
   [countWhen (has survivorStatus) 24,note (has survivorStatus) "Only this survivor's premium."],
   [money (ok && y.timelyElectionStartingMonth.isNone) 0],
   say ok "Check any Treasury exceptions.",
   [countWhen (ok && y.timelyElectionStartingMonth.isSome) (y.timelyElectionStartingMonth.getD 0)],
   [countWhen ok live.length,note ok "Irrevocable for subsequent eligible months in that year."],
   [countWhen ok live.length,note ok "Exclude these months from §36B."],
   say coordination "Coordinate HCTC and premium assistance advances.",
   [money coordination (jointHealthExcess y),
    note coordination "Excess before any applicable §36B(f)(2) limit."],
   [money coordination (y.advances7527+y.acaAdvances)],
   [money coordination (fullHctc y+y.independent36BForOtherMonths)],
   [requireReview (coordination && y.advances7527 > 0 && y.independent36BForOtherMonths > 0)
    "Apply the §36B(f)(2) substitution and cap through the original Form 8885 and 8962 worksheets."],
   say ok "Apply Treasury implementation regulations."]

end TaxLaw.BusinessCreditsLaw
