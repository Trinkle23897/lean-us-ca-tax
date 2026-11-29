import TaxLaw.FoundationReturns

namespace TaxLaw.CharityDuty
open SourceReading Lean

structure ProgramInvest where
  jeopardizes : Bool
  primaryCharity : Bool
  significantEarningOrAppreciationPurpose : Bool
  soldOrDisposed : Bool
  proceedsJeopardize : Bool
def dangerous (q : ProgramInvest) :=
  q.jeopardizes && !(q.primaryCharity && !q.significantEarningOrAppreciationPurpose)
def safeAgain (q : ProgramInvest) := q.soldOrDisposed && !q.proceedsJeopardize
def jeopardy : Article "US:4944" :=
  ⟨direct (fun s : ProgramInvest × Taxable => dangerous s.1 && s.2.event == .jeopardy)
    (fun s => (safeAgain s.1,(collect s.2).toOption))⟩
theorem program_exception (x : ProgramInvest) (h : x.primaryCharity)
    (k : !x.significantEarningOrAppreciationPurpose) : !dangerous x := by
  simp_all [dangerous]

inductive Payment where
  | grantToIndividualForTravelStudy (objective approvedInAdvance demonstratedPurpose : Bool)
  | grantToOrganization (eligibleRecipient monitoredUse fullGranteeReport detailedIRSReport : Bool)
  | other
  deriving Repr, FromJson, ToJson

def qualifiedGrant : Payment → Bool
  | .grantToIndividualForTravelStudy a b c => a && b && c
  | .grantToOrganization ok monitor fromRecipient toIRS =>
    ok || (monitor && fromRecipient && toIRS)
  | .other => true

structure Expenditure where
  privateFoundation : Bool
  otherwiseExemptCharity : Bool
  influencedCandidateCampaignOrPrimarilyPromotingCandidacy : Bool
  lobbying4945e : Bool
  electionOrRegistrationOutside4945f : Bool
  forbiddenPurpose : Bool
  payment : Payment
  facts : Taxable
  deriving Repr, ToJson, FromJson

def political (s : Expenditure) :=
  s.otherwiseExemptCharity && s.influencedCandidateCampaignOrPrimarilyPromotingCandidacy
def expenditure (s : Expenditure) : Option Event :=
  if political s then some .political else
  if s.privateFoundation && (s.lobbying4945e || s.electionOrRegistrationOutside4945f ||
       s.forbiddenPurpose || !qualifiedGrant s.payment) then some .foundationSpent else none

structure Spending where
  under : Option Nat
  alsoBar4958 : Bool
  levy : Option Charges
  deriving Repr, ToJson, DecidableEq

def spending (s : Expenditure) : Except String Spending := do
  if !s.facts.eventAndDistinctPeriodsEstablished then throw "Determine every purpose and establish §4945 and §4955 scope including recipient and exclusions."
  match expenditure s with
  | none => return ⟨none,false,none⟩
  | some e =>
    let bill ← collect {s.facts with event := e}
    return ⟨some (sectionNo e),e == .political,some bill⟩
def spendingRule (e : Event) :=
  direct (fun s => expenditure s == some e) (fun s => (spending s).toOption)
def unreasonableSpending : Article "US:4945" := ⟨spendingRule .foundationSpent⟩
def targetedExpenses : Article "US:4955" := ⟨spendingRule .political⟩

theorem political_precedence (q : Expenditure) (yes : political q) :
    expenditure q = some .political ∧ expenditure q ≠ some .foundationSpent := by
  simp [expenditure,yes]

def awarded (report politicalPurpose : Bool) : Expenditure :=
  ⟨true,true,politicalPurpose,false,false,false,.grantToOrganization false true true report,
    fixed .foundationSpent 206⟩
theorem three_reports :
    expenditure (awarded true false) = none ∧
    expenditure (awarded false false) = some .foundationSpent ∧
    expenditure (awarded false true) = some .political := by decide +kernel

structure Hospital where
  exemptSubject501r : Bool
  lastCompliantAssessmentYear : Option Nat
  timelyImplementationStrategy : Bool
  exceptionOrCorrectionAvoidsFailure : Bool
def failedYear (year : Nat) (h : Hospital) :=
  h.exemptSubject501r && !h.exceptionOrCorrectionAvoidsFailure &&
    !(h.lastCompliantAssessmentYear.any (fun d => d ≤ year && year ≤ d+2) &&
       h.timelyImplementationStrategy)
def hospitalLevy (ys : List Hospital) :=
  50000*(ys.filter (failedYear 2025)).length
def assessmentFailure : Article "US:4959" := ⟨direct (fun _ => true) hospitalLevy⟩
theorem once_per_facility :
    hospitalLevy [⟨true,some 2022,false,false⟩,
      ⟨true,some 2023,true,false⟩,⟨true,some 2023,false,false⟩] = 100000 := by decide +kernel

structure Shelter where
  chargeableEntity : Bool
  classifiedAtEntryOrSubsequentlyListed : Bool
  knewOrShouldHaveKnownAtEntry : Bool
  partyByEnactment : Bool
  allocableNetAfterTaxes : Nat
  allocableProceeds : Nat
  coveredManagerApprovalsWithKnowledge : Nat
def shelterDuty (x : Shelter) :=
  let v := max (4*x.allocableNetAfterTaxes) (3*x.allocableProceeds)
  let factor := if x.knewOrShouldHaveKnownAtEntry && !x.partyByEnactment then 100 else 21
  (if x.chargeableEntity then DRD.ratio factor 400 v else 0,
    20000*x.coveredManagerApprovalsWithKnowledge)
def shelterLevy : Article "US:4965" :=
  ⟨direct Shelter.classifiedAtEntryOrSubsequentlyListed shelterDuty⟩
end TaxLaw.CharityDuty
