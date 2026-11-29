import TaxLaw.CreditDuties
namespace TaxLaw.FilingCredit
open Lean
-- Required metrics and transmission duties. The two Senate
-- committees are intentionally different in the selected versions.
inductive Metric where
  | claimReturns | personsRepresented | qualifyingChildren | averageCredit
  | distributionByDependentsAndBothIncomeRanges
  | familiesLiftedByStateAndWithEstimatedFederalCredit
  deriving Repr, ToJson, DecidableEq

inductive RecipientCommittee where
  | senateBudgetFiscal | assemblyBudget | senateAppropriations | assemblyAppropriations
  | senateRevenueTaxation | senateGovernanceFinance | assemblyRevenueTaxation
  | senateHumanServices | assemblyHumanServices
  deriving Repr, ToJson, DecidableEq

def metrics : CreditCA → List Metric
  | .earned => [.claimReturns,.personsRepresented,.averageCredit,.distributionByDependentsAndBothIncomeRanges,
      .familiesLiftedByStateAndWithEstimatedFederalCredit]
  | .young => [.claimReturns,.qualifyingChildren,.averageCredit]
  | .foster => [.claimReturns,.averageCredit]

def recipients (credit : CreditCA) : List RecipientCommittee :=
  [.senateBudgetFiscal,.assemblyBudget,.senateAppropriations,.assemblyAppropriations,
    if credit == .earned then .senateRevenueTaxation else .senateGovernanceFinance,
    .assemblyRevenueTaxation,.senateHumanServices,.assemblyHumanServices]

structure Reporting where
  annualWrittenFTBReport : Bool
  contents : List Metric
  requiredCommittees : List RecipientCommittee
  explicitGovCode9795 : Bool
  reportDisclosureException19542 : Bool
  deriving Repr, ToJson, DecidableEq

def reporting (k : CreditCA) : Reporting :=
  ⟨true,metrics k,recipients k,k == .foster,k == .foster⟩

theorem common_measures (c : CreditCA) :
    let q := reporting c
    q.annualWrittenFTBReport ∧ .claimReturns ∈ q.contents ∧ .averageCredit ∈ q.contents ∧
      (.qualifyingChildren ∈ q.contents ↔ c = .young) ∧
      (.familiesLiftedByStateAndWithEstimatedFederalCredit ∈ q.contents ↔ c = .earned) ∧
      (.personsRepresented ∈ q.contents ↔ c = .earned) ∧
      (.distributionByDependentsAndBothIncomeRanges ∈ q.contents ↔ c = .earned) := by
  cases c <;> decide +kernel

theorem delivery_duty (c : CreditCA) :
    let q := reporting c
    q.requiredCommittees.length = 8 ∧ q.requiredCommittees.Nodup ∧
      (.senateRevenueTaxation ∈ q.requiredCommittees ↔ c = .earned) ∧
      (.senateGovernanceFinance ∈ q.requiredCommittees ↔ c ≠ .earned) ∧
      (q.explicitGovCode9795 ∧ q.reportDisclosureException19542 ↔ c = .foster) := by
  cases c <;> decide +kernel

-- One eligible household for the reporting estimates. Income and
-- poverty threshold are outside inputs. No population is inferred.
def lifted (income : Int) (threshold state federal : Nat) : Bool × Bool :=
  let below := 2*income < (threshold:Int)
  (below && 2*(income+state) ≥ threshold, below && 2*(income+state+federal) ≥ threshold)

theorem strict_poverty (income : Int) (poverty ca us : Nat) :
    ((lifted income poverty ca us).1 → (lifted income poverty ca us).2) ∧
    (2*income = poverty → lifted income poverty ca us = (false,false)) := by
  simp [lifted]; omega

inductive StateTask where
  | report (credit : CreditCA)
  | checkUse (approved qualifiedPlacement needed received proposedUseDirect : Bool)
  | rule (credit : CreditCA) (action : Instrument) (purpose filed ended : Bool)
  | taxpayer (usesITIN request newSSN : Bool)
  | estimate (income : Int) (threshold ca us : Nat)
  | payment (budget : AuditBudget) (raw : Nat)
  deriving FromJson, ToJson, Repr

inductive StateAnswer where
  | duties (board : Reporting)
  | verification (duties : Verification)
  | regulation (v : Rulemaking)
  | papers (v : ItinDuties)
  | lifted (alone combined : Bool)
  | scaled (numerator denominator : Nat)
  deriving Repr, ToJson, DecidableEq

def stateDuties : StateTask → StateAnswer
  | .report c => .duties (reporting c)
  | .checkUse a q n r p => .verification (fosterVerification a q n r p)
  | .rule c k p f e => .regulation (rulemaking c k p f e)
  | .taxpayer a b c => .papers (itinDuties a b c)
  | .estimate i n ca us => let l := lifted i n ca us; .lifted l.1 l.2
  | .payment b raw => let p := applyRaw b raw; .scaled p.1 p.2
end TaxLaw.FilingCredit
