import TaxLaw.ProjectCreditTerms
import TaxLaw.PaymentsLedger

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

inductive CoverageEntitlement where
  | tradeAllowance | breakInTraining | unemploymentWithoutDisqualifiers | tradeGraceMonth
  | alternativeWorker | alternativeGraceMonth | pbgc (ageAtMonthStart : Nat)
  | formerSpouse (divorce : Date) | survivingSpouse (death : Date)
  | survivorOrTheirClaimant (death : Date)
  | outside
  deriving Repr, DecidableEq, ToJson, FromJson

def coveredByTrade : CoverageEntitlement → Bool
  | .tradeAllowance | .breakInTraining | .unemploymentWithoutDisqualifiers | .tradeGraceMonth => true
  | _ => false
def coveredByAlternative (s : CoverageEntitlement) :=
  s == .alternativeWorker || s == .alternativeGraceMonth
def subsidyStatus (s : CoverageEntitlement) (first : Date) :=
  match s with
  | .formerSpouse d | .survivingSpouse d | .survivorOrTheirClaimant d => creditPeriodContains d 2 first
  | .pbgc age => decide (age ≥ 55)
  | .outside => false
  | _ => true

inductive HctcPlan where
  | cobra | continuation | riskPool | stateEmployee | comparableToState
  | publicGroup | issuer | administrator | employer | privateSector | onlyStateFunded
  | spouseGroup | individualOffExchange | bankruptcyVeba | other
  deriving Repr, DecidableEq, ToJson, FromJson

def partnerArrangement (p : HctcPlan) :=
  p == .publicGroup || p == .issuer || p == .administrator || p == .employer
def requiresState (p : HctcPlan) :=
  partnerArrangement p || [.continuation,.riskPool,.stateEmployee,.comparableToState,
    .privateSector,.onlyStateFunded].contains p
def alternativeEmployerTest (p : HctcPlan) :=
  p != .other && p != .cobra && p != .continuation && !partnerArrangement p

structure HistoricPolicy where
  plan : HctcPlan
  fsaOrSimilar : Bool
  almostAllExcepted : Bool
  electedByState : Bool
  guaranteedEnrollment : Bool
  noPreexistingLimits : Bool
  comparablePremium : Bool
  similarBenefits : Bool
  deriving Repr, ToJson, FromJson

def stateSafeguards (p : HistoricPolicy) :=
  p.electedByState && p.guaranteedEnrollment && p.noPreexistingLimits && p.comparablePremium && p.similarBenefits
def qualifiedHistoricPlan (p : HistoricPolicy) :=
  p.plan != .other && !p.fsaOrSimilar && !p.almostAllExcepted &&
    (!requiresState p.plan || stateSafeguards p)

/-- Employer amounts include §125 cafeteria substitutions, including
    those of a spouse's employer. Test the strongest offered and held
    plans that meet each relevant statutory definition. -/
structure HistoricCoverage where
  policy : HistoricPolicy
  grossPaidIncluding7527 : Nat
  archerOrHsa : Nat
  employerCoveredShareBps : Nat
  qualifiedNonexcludedOfferedShareBps : Nat
  alternativeRecipient : Bool
  otherNonexcludedHeldPlanSubsidized : Bool
  entitledMedicareAOrInB : Bool
  medicaidOrChipExcluding1928 : Bool
  federalEmployeesHealth : Bool
  militaryBenefits : Bool
  rescuePremiumAssistance : Bool
  deriving Repr, ToJson, FromJson

def alternateBlock (c : HistoricCoverage) :=
  c.alternativeRecipient &&
   (c.qualifiedNonexcludedOfferedShareBps ≥ 5000 || c.otherNonexcludedHeldPlanSubsidized ||
     (alternativeEmployerTest c.policy.plan && c.employerCoveredShareBps > 0))
def otherSubsidy (c : HistoricCoverage) :=
  c.employerCoveredShareBps ≥ 5000 || alternateBlock c || c.medicaidOrChipExcluding1928 ||
    c.federalEmployeesHealth || c.militaryBenefits || c.rescuePremiumAssistance
def policyPaid (c : HistoricCoverage) :=
  if qualifiedHistoricPlan c.policy && !otherSubsidy c && !c.entitledMedicareAOrInB
  then c.grossPaidIncluding7527 - c.archerOrHsa else 0

inductive FamilyRole where
  | spouse | dependent | custodialChild | noncustodialChild | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure HctcPerson where
  relation : FamilyRole
  memberAtQualifyingEvent : Bool
  coverage : HistoricCoverage
  deriving Repr, ToJson, FromJson

structure HctcMonth where
  first : Date
  status : CoverageEntitlement
  qualifyingSpouseOnJointReturn : Bool
  previousCreditableMonths : Nat
  coveredAndPremiumPaid : Bool
  imprisoned : Bool
  coverage : HistoricCoverage
  firstEntitledMedicare : Option Date
  family : List HctcPerson
  deriving Repr, ToJson, FromJson

def allowedMember (m : HctcMonth) (bothEligibleMfs : Bool) (f : HctcPerson) :=
  let status := match m.status with
    | .formerSpouse _ | .survivingSpouse _ => f.memberAtQualifyingEvent
    | .survivorOrTheirClaimant _ => false
    | _ => true
  status && (f.relation == .dependent || f.relation == .custodialChild ||
    (f.relation == .spouse && !bothEligibleMfs))
def medicareFamilyMonth (m : HctcMonth) :=
  m.coverage.entitledMedicareAOrInB && m.firstEntitledMedicare.any (fun d => creditPeriodContains d 2 m.first)
def activeCoverage (m : HctcMonth) :=
  2018 ≤ m.first.year && m.first.year ≤ 2021 && subsidyStatus m.status m.first &&
    m.coveredAndPremiumPaid && qualifiedHistoricPlan m.coverage.policy && !otherSubsidy m.coverage &&
    !m.imprisoned && (!m.coverage.entitledMedicareAOrInB || medicareFamilyMonth m)
def monthPremium (m : HctcMonth) (bothEligibleMfs : Bool) :=
  policyPaid m.coverage + ((m.family.filter (allowedMember m bothEligibleMfs)).map
    (fun f => policyPaid f.coverage)).sum

structure CoverageYear where
  year : Nat
  months : List HctcMonth
  bothEligibleMfs : Bool
  dependentOfAnother : Bool
  timelyElectionStartingMonth : Option Nat
  advances7527 : Nat
  acaAdvances : Nat
  independent36BForOtherMonths : Nat
  completeStatusesPremiumAllocationsAndOffsets : Bool
  deriving Repr, ToJson, FromJson

def validPremium (c : HistoricCoverage) :=
  c.employerCoveredShareBps ≤ 10000 && c.qualifiedNonexcludedOfferedShareBps ≤ 10000 &&
    c.archerOrHsa ≤ c.grossPaidIncluding7527
def coverageKnown (y : CoverageYear) :=
  y.completeStatusesPremiumAllocationsAndOffsets && 2018 ≤ y.year && y.year ≤ 2025 &&
    y.timelyElectionStartingMonth.all (fun n => 1 ≤ n && n ≤ 12) &&
    decide (y.months.map (fun m => m.first.month)).Nodup &&
    y.months.all (fun m => m.first.valid && m.first.day == 1 && m.first.year == y.year &&
      m.firstEntitledMedicare.all (·.valid) && (coveredByAlternative m.status == m.coverage.alternativeRecipient) &&
      validPremium m.coverage && m.family.all (fun f => validPremium f.coverage))
def qualifyingMonths (y : CoverageYear) :=
  if y.dependentOfAnother || !coverageKnown y then [] else
    y.months.filter fun m => activeCoverage m && y.timelyElectionStartingMonth.any (· ≤ m.first.month)
def netPremium (y : CoverageYear) := ((qualifyingMonths y).map (monthPremium · y.bothEligibleMfs)).sum
def fullHctc (y : CoverageYear) :=
  if y.year > 2021 then 0 else DRD.ratio 29 40 (netPremium y)
def hctcRefund (y : CoverageYear) := fullHctc y - y.advances7527
def jointHealthExcess (y : CoverageYear) :=
  if coverageKnown y && y.year ≤ 2021 && (y.advances7527 > 0 || !(qualifyingMonths y).isEmpty) then
    y.advances7527 + y.acaAdvances - (fullHctc y + y.independent36BForOtherMonths)
  else 0

theorem subsidy_ends_after_2021 (y : CoverageYear) (late : y.year > 2021) :
    hctcRefund y = 0 := by simp [hctcRefund,fullHctc,late]

def tradeFamily (year : Nat) : CoverageYear :=
  let policy := HistoricPolicy.mk .cobra false false false false false false false
  let c := HistoricCoverage.mk policy 800 0 4600 0 false false false false false false false
  let child := HctcPerson.mk .custodialChild true {c with grossPaidIncluding7527 := 200}
  let m := HctcMonth.mk ⟨year,2,1⟩ .tradeAllowance false 3 true false c none [child]
  ⟨year,[m],false,false,some 2,if year ≤ 2021 then 400 else 0,1000,500,true⟩

def familyAfterMedicare (month : Nat) : CoverageYear :=
  let q := tradeFamily 2021
  let months := q.months.map fun m => {m with
    first := ⟨2021,month,1⟩, firstEntitledMedicare := some ⟨2019,7,1⟩,
    coverage := {m.coverage with entitledMedicareAOrInB := true}}
  {q with months,timelyElectionStartingMonth := some month,advances7527 := 0}

theorem coordinated_health_advance :
    hctcRefund (tradeFamily 2021) = 325 ∧ jointHealthExcess (tradeFamily 2021) = 175 ∧
    hctcRefund (tradeFamily 2022) = 0 ∧
    fullHctc (familyAfterMedicare 6) = 145 ∧ fullHctc (familyAfterMedicare 7) = 0 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
