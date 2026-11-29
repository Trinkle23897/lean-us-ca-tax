import TaxLaw.Stewardship
import TaxLaw.BusinessExpenses

namespace TaxLaw.Improvement
open SourceReading

def initial (cost : Nat) := min cost (5000-(cost-50000))

def start (eligible period elapsed : Nat) :=
  let writeoff := if elapsed == 0 then 0 else initial eligible
  let later := Research.recognized (eligible-writeoff) period elapsed
  (writeoff,later,eligible-writeoff-later)

theorem reduced (c : Nat) :
    (c ≥ 55000 → initial c = 0) ∧
    (50000 ≤ c → c ≤ 55000 → c+initial c = 55000) := by
  unfold initial; omega

structure Start where
  operatingTypeWouldBeDeductibleInActiveTrade : Bool
  beforeBeginningToInvestigateCreateOrAnticipateTrade : Bool
  /-- Net of payments separately governed by §§163(a),164,174,174A. -/
  costNetOfOtherDeductibleItems : Nat
  electedIncludingByDefault : Bool
  monthsSinceActiveTradeBegan : Nat

def startup : Article "US:195" :=
  ⟨direct (fun x : Start => x.operatingTypeWouldBeDeductibleInActiveTrade &&
    x.beforeBeginningToInvestigateCreateOrAnticipateTrade && x.electedIncludingByDefault)
    (fun x => start x.costNetOfOtherDeductibleItems 180 x.monthsSinceActiveTradeBegan)⟩
def localStartup : Article "CA:24414" := ⟨startup.rule⟩

structure Form where
  incidentToCreation : Bool
  chargeableToCapital : Bool
  amortizableIfLimitedLife : Bool
  syndicationOrSaleOfShares : Bool
  cost : Nat
  timelyElected : Bool
  chosenAndRetainedMonths : Nat
  activeMonths : Nat

def creation (x : Form) := x.incidentToCreation && x.chargeableToCapital &&
  x.amortizableIfLimitedLife && !x.syndicationOrSaleOfShares
def validPeriod (ca : Bool) (x : Form) :=
  x.timelyElected && (if ca then decide (x.chosenAndRetainedMonths ≥ 180) else x.chosenAndRetainedMonths == 180)
def formRule (s : Bool) := direct (fun x => creation x && validPeriod s x)
  (fun x => start x.cost x.chosenAndRetainedMonths x.activeMonths)
def federalFormation : Article "US:248" := ⟨formRule false⟩
def partnershipFormation : Article "US:709" := ⟨formRule false⟩
def stateFormation : Article "CA:24407" := ⟨formRule true⟩
def organization : Article "CA:24408" := ⟨direct (fun _ => true) creation⟩
def electOrganization : Article "CA:24409" := ⟨direct (fun _ => true) (validPeriod true)⟩

theorem longer_election (x : Form) (longer : x.chosenAndRetainedMonths > 180)
    (timely : x.timelyElected = true) :
    validPeriod true x = true ∧ validPeriod false x = false := by
  simp [validPeriod,timely]; omega

def companyPhysician : Article "CA:24415" :=
  ⟨direct (fun p : Bool × Expense.Doctor => p.1 && p.2.paymentYear ≤ p.2.asOfYear)
    (fun p => Expense.coverage p.2)⟩

structure Intangible where
  qualifiedAcquisitionAndActivity : Bool
  selfCreatedWithoutException : Bool
  excludedFinancialPropertyLandContractOrSoftware : Bool
  barredByAntiChurning : Bool
  basis : Nat
  monthsFromApplicableStartBeforeDisposition : Nat
  otherwiseRecognizableLoss : Nat
  retainsAnotherAcquiredInSameTransaction : Bool

def goodwill (x : Intangible) :=
  let taken := Research.recognized x.basis 180 x.monthsFromApplicableStartBeforeDisposition
  let preserved := if x.retainsAnotherAcquiredInSameTransaction then x.otherwiseRecognizableLoss else 0
  (taken,x.basis-taken,x.otherwiseRecognizableLoss-preserved,preserved)

def intangibles : Article "US:197" :=
  ⟨direct (fun x => x.qualifiedAcquisitionAndActivity && !x.selfCreatedWithoutException &&
    !x.excludedFinancialPropertyLandContractOrSoftware && !x.barredByAntiChurning) goodwill⟩
def stateIntangible : Article "CA:24355.5" := ⟨intangibles.rule⟩

theorem no_separate_loss (x : Intangible) (still : x.retainsAnotherAcquiredInSameTransaction = true) :
    (goodwill x).2.2 = (0,x.otherwiseRecognizableLoss) := by simp [goodwill,still]

structure TermInterest where
  related267HoldsRemainder : Bool
  governed273OrStrippedPreferred305e : Bool
  otherwiseAllowable : Nat
  adjustmentFor167d : Nat

def termInterest : Article "CA:24368.1" :=
  ⟨direct (fun x : TermInterest => x.related267HoldsRemainder && !x.governed273OrStrippedPreferred305e)
    (fun x => (0,(-(x.otherwiseAllowable:Int)),x.otherwiseAllowable-x.adjustmentFor167d))⟩

structure Lease where
  acquisitionCost : Nat
  attributableToRemainingTermWithoutLesseeOptions : Nat
  ordinaryTerm : Nat
  additionalOptionsAndReasonablyExpectedRenewals : Nat

def mustExtend (l : Lease) := decide (l.attributableToRemainingTermWithoutLesseeOptions*4 < l.acquisitionCost*3)
def lessee : Article "US:178" := ⟨direct mustExtend
  (fun l => l.ordinaryTerm+l.additionalOptionsAndReasonablyExpectedRenewals)⟩
def stateLease : Article "CA:24373" := ⟨lessee.rule⟩

structure Circulation where
  establishMaintainOrIncreasePeriodicalCirculation : Bool
  acquisitionLandDepreciablePropertyOrPublisher : Bool
  alternativeElection : Bool
  cost : Nat

def published : Article "US:173" := ⟨direct (fun x : Circulation =>
  x.establishMaintainOrIncreasePeriodicalCirculation &&
    !x.acquisitionLandDepreciablePropertyOrPublisher && !x.alternativeElection)
  Circulation.cost⟩
def readers : Article "CA:24364" := ⟨published.rule⟩

end TaxLaw.Improvement
