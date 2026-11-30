import TaxLaw.AnnualResearchDeductions
import TaxLaw.DesignatedExpenseCredit

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

/-- 2025 credits determined for the current year, before §38(c).
    Pass payroll credits into the §41 gross amount. Reduced elections
    must be timely on the original return. Carryovers have no new offset. -/
structure CreditAddbacks where
  wage45P : Nat := 0
  leave45S : Nat := 0
  hiring51 : Nat := 0
  zone1396 : Nat := 0
  testing : TrialYear
  otherwiseDeductibleTesting : Nat
  otherwiseCapitalTesting : Nat
  research : Research.Offset
  domesticTakenIntoAccount : Nat
  lowSulfur45H : Nat := 0
  health36B : Nat := 0
  employer45R : Nat := 0
  creditsElectionsAndGroupVerified : Bool
  deriving Repr, ToJson, FromJson

def trialsKnown (y : TrialYear) :=
  !y.elected45C ||
   (y.aggregationAllocationAndFundingKnown && y.costsPaidOrIncurredThisYear.all datesForDesignatedCost)

def trialCredit (y : TrialYear) :=
  if y.elected45C then DRD.ratio (if y.reducedCredit280C then 79 else 100) 400 (trialBase y)
  else 0

def trialsOffset (y : TrialYear) := if y.reducedCredit280C then 0 else trialCredit y

def testsExpensed (q : CreditAddbacks) := min (trialsOffset q.testing) q.otherwiseDeductibleTesting
def testsCapitalized (q : CreditAddbacks) := trialsOffset q.testing - q.otherwiseDeductibleTesting

theorem testing_overflow (q : CreditAddbacks) :
    testsExpensed q + testsCapitalized q = trialsOffset q.testing ∧
    testsExpensed q ≤ q.otherwiseDeductibleTesting := by
  simp only [testsExpensed,testsCapitalized]
  omega

def coordinatedRows (q : CreditAddbacks) : CreditRows :=
  let y := q.testing
  let group := q.creditsElectionsAndGroupVerified
  let active := group && trialsKnown y && y.elected45C
  let clinical := active && testsCapitalized q ≤ q.otherwiseCapitalTesting
  let expensed := clinical && !y.reducedCredit280C
  let overflow := expensed && testsCapitalized q > 0
  let reducedTrial := clinical && y.reducedCredit280C
  let grossTrial := trialCredit {y with reducedCredit280C := false}
  let c := ExpenseLaw.coordinated .federal (.regular,q.research)
  let lab := group && c.reducesExpense ≤ q.domesticTakenIntoAccount
  let cut := lab && q.research.timelyReducedCreditElection
  [[money group (q.wage45P+q.leave45S+q.hiring51+q.zone1396),
    note group "Allocate by §52. §45A expired. For 2025 apply §45S to wages only. Premium change begins in 2026",
    requireReview (!group) "Check current-year determinations, aggregation, overlapping expenses and elections"],
   [money expensed (testsExpensed q),requireReview (y.elected45C && !clinical) "Check testing expenses and available capital"],
   [note overflow "Deductible testing expenses exhausted"],
   [money overflow grossTrial],
   [money overflow q.otherwiseDeductibleTesting],
   [money overflow (testsCapitalized q),note overflow "Reduce capital account"],
   [note reducedTrial "Elect reduced §45C credit"],
   [money reducedTrial 0,note reducedTrial "Keep both cost accounts"],
   [money reducedTrial (trialCredit y)],
   [fractional reducedTrial (79*trialBase y) 400],
   [fractional reducedTrial (trialBase y) 4],
   [fractional reducedTrial (21*trialBase y) 400],
   [fractional reducedTrial (trialBase y) 4],
   [rateWhen reducedTrial 2100],
   [note reducedTrial "Prescribed irrevocable election on return by extended due date"],
   [note clinical "Apply §41(f)(1) aggregation and allocation to testing"],
   [money (lab && !cut) c.reducesExpense,note (lab && !cut) "Reduce deductible or capitalized domestic costs including the payroll portion",
    requireReview (!lab) "Check §41 credit, domestic deductions and capital account"],
   [note cut "Elect reduced research credit"],
   [money cut 0,note cut "No reduction of domestic cost"],
   [money cut c.earned],
   [fractional cut (79*q.research.gross) 100],
   [money cut q.research.gross],
   [fractional cut (21*q.research.gross) 100],
   [money cut q.research.gross],
   [rateWhen cut 2100],
   [note cut "Prescribed irrevocable election on return by extended due date"],
   [note lab "Apply §280C(b)(3) as referenced in §280C(c)(3)"],
   [money group q.lowSulfur45H,note group "Reduce otherwise allowed deductions"],
   [money group 0,note group "No current §45N credit in 2025"],
   [money group 0,note group "No current §45O credit in 2025"],
   [money group q.health36B,note group "Remove credited qualified plan premiums from deductible amounts"],
   [money group q.employer45R,note group "Remove credited employer premiums"]]

def labAddbacks (reduced : Bool) : CreditAddbacks :=
  {testing := ⟨[exampleTrial],true,true,reduced⟩,otherwiseDeductibleTesting := 4000,
   otherwiseCapitalTesting := 36000,research := ⟨7000,reduced⟩,domesticTakenIntoAccount := 70000,
   creditsElectionsAndGroupVerified := true}

theorem group_addback_choice :
    testsExpensed (labAddbacks false) = 4000 ∧ testsCapitalized (labAddbacks false) = 6000 ∧
    trialCredit (labAddbacks true).testing = 7900 ∧ testsExpensed (labAddbacks true) = 0 ∧
    testsCapitalized (labAddbacks true) = 0 := by decide +kernel

inductive ResearchOutlays where
  | foreignProject (x : ResearchOutlay)
  | domesticProject (x : ResearchOutlay)
  | expenseAdjustments (q : CreditAddbacks)
  deriving Repr, ToJson, FromJson

def researchExpensePlan : ResearchOutlays → Plan CreditEffect
  | .foreignProject x => ⟨"US:174",foreignCostRows x⟩
  | .domesticProject x => ⟨"US:174A",domesticCostRows x⟩
  | .expenseAdjustments q => ⟨"US:280C",coordinatedRows q⟩

abbrev researchEntriesRule := readPlan researchExpensePlan

theorem researchEntries_cases (k : String) (x : ResearchOutlays) (v : Judgments CreditEffect) :
    resolve (researchEntriesRule k) x = some v ↔ permits (researchEntriesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
