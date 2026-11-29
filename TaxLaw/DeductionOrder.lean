import TaxLaw.SourceReading

namespace TaxLaw.Expense
open SourceReading

inductive Part where
  | general | individual | corporate
  deriving DecidableEq
inductive Use where
  | createOrCollectIncome | protectIncomeProducingProperty | taxProceeding | personal

structure Candidate where
  part : Part
  person : Part
  otherwiseAllowable : Nat
  barredPartIX : Nat

def fits (p : Part) (x : Candidate) :=
  x.part == p && (p == .general || x.person == p) && x.barredPartIX ≤ x.otherwiseAllowable
def finalAmount (x : Candidate) := x.otherwiseAllowable-x.barredPartIX

theorem exception_over_allowance (x : Candidate) (bar : x.barredPartIX = x.otherwiseAllowable) :
    finalAmount x = 0 := by simp [finalAmount,bar]

def general : Article "US:161" := ⟨direct (fits .general) finalAmount⟩
def individual : Article "US:211" := ⟨direct (fits .individual) finalAmount⟩
def corporate : Article "US:241" := ⟨direct (fits .corporate) finalAmount⟩
def prohibited : Article "US:261" := ⟨direct (fun x => x.barredPartIX ≤ x.otherwiseAllowable) finalAmount⟩

structure Job where
  individual : Bool
  use : Use
  ordinaryNecessaryPaidOrIncurredThisYear : Bool
  amount : Nat
  miscellaneousItemized : Bool
  allocatedToExemptIncomeOrOtherwiseBarred : Nat

def related (x : Job) :=
  x.individual && x.ordinaryNecessaryPaidOrIncurredThisYear &&
    match x.use with | .personal => false | _ => true
def producible (x : Job) :=
  if x.miscellaneousItemized then 0 else x.amount-x.allocatedToExemptIncomeOrOtherwiseBarred
def producingIncome : Article "US:212" := ⟨direct related producible⟩

structure PrivateExpense where
  personalLivingOrFamily : Bool
  individualFirstResidentialBasicPhoneChargeIncludingTaxes : Bool
  otherwiseExpresslyAuthorized : Bool
  amount : Nat

def personal : Article "US:262" := ⟨direct (fun x =>
    (x.personalLivingOrFamily || x.individualFirstResidentialBasicPhoneChargeIncludingTaxes) &&
    !x.otherwiseExpresslyAuthorized) PrivateExpense.amount⟩

inductive Recipient where
  | estate | successorPropertySubjectToObligation | receivesRelatedIncome | neither
  deriving DecidableEq

structure Obligation where
  notDeductibleByDecedent : Bool
  provision : Nat
  estateLiable : Bool
  successor : Recipient
  yearPaid : Nat
  yearIncomeReceived : Nat
  amount : Nat

def follows (o : Obligation) :=
  o.notDeductibleByDecedent && if o.provision == 611 then o.successor == .receivesRelatedIncome
  else [162,163,164,212,27].contains o.provision &&
    (if o.estateLiable then o.successor == .estate else o.successor == .successorPropertySubjectToObligation)
def deductionYear (o : Obligation) :=
  (if o.provision == 611 then o.yearIncomeReceived else o.yearPaid, o.provision == 27, o.amount)

def decedent : Article "US:226" := ⟨direct follows deductionYear⟩

/-- Each amount below represents the denied portion, before
    consideration of independently authorized deductions. -/
def terminating : Article "US:273" :=
  ⟨direct (fun x : Bool × Nat => x.1) (fun x => ("lifeOrTerminableGiftInterestShrinkageDisallowed",x.2))⟩

inductive Charge where
  | feePPACA9008 | repurchase4501 | drug5000D | wagesWithheld18662Or13020
  | sportsLeagueOwnerFineImposedByOwnLeague
  deriving DecidableEq

def deny (issue : Charge) (firstYear : Nat := 0) :=
  direct (fun x : Charge × Nat × Nat => x.1 == issue && x.2.1 ≥ firstYear) (fun x => x.2.2)
def levy : Article "CA:17240" := ⟨deny .feePPACA9008⟩
def companyLevy : Article "CA:24345.5" := ⟨deny .feePPACA9008⟩
def repurchase : Article "CA:24345.6" := ⟨deny .repurchase4501⟩
def drugCharge : Article "CA:24345.7" := ⟨deny .drug5000D⟩
def withholding : Article "CA:17222" := ⟨deny .wagesWithheld18662Or13020⟩
def team : Article "CA:17228" := ⟨deny .sportsLeagueOwnerFineImposedByOwnLeague 2014⟩
def ownerCompany : Article "CA:24343.8" := ⟨team.rule⟩

structure Regulated where
  year : Nat
  tradeTrafficsInScheduleIorII : Bool
  prohibitedFederallyOrInThatState : Bool
  licensedCommercialCannabisBPCDivision10 : Bool
  deductionsBefore : Nat
  creditsBefore : Nat

def blocked (x : Regulated) := x.tradeTrafficsInScheduleIorII && x.prohibitedFederallyOrInThatState
def waived (x : Regulated) := 2020 ≤ x.year && x.year < 2030 && x.licensedCommercialCannabisBPCDivision10
def denied (state : Bool) (x : Regulated) :=
  if blocked x && !(state && waived x) then (x.deductionsBefore,x.creditsBefore) else (0,0)

theorem license_does_not_change_federal (x : Regulated) (b : blocked x = true) (w : waived x = true) :
    denied true x = (0,0) ∧ denied false x = (x.deductionsBefore,x.creditsBefore) := by
  simp [denied,b,w]

def refusal : Article "US:280E" := ⟨direct blocked (denied false)⟩
def permit : Article "CA:17209" := ⟨direct waived (denied true)⟩

structure Gambling where
  gains : Nat
  losses : Nat
  otherOtherwiseDeductibleExpenses : Nat

def wagers (state : Bool) (x : Gambling) :=
  if state then min x.gains x.losses + x.otherOtherwiseDeductibleExpenses
  else min x.gains (x.losses+x.otherOtherwiseDeductibleExpenses)

theorem state_2025 (x : Gambling) :
    wagers false x ≤ wagers true x ∧ wagers false x ≤ x.gains := by simp [wagers]; omega

def wagering : Article "CA:17204.2" := ⟨direct (fun _ => true) (wagers true)⟩

end TaxLaw.Expense
