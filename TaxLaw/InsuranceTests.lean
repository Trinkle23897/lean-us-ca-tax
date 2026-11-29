import TaxLaw.PublicPartnership

namespace TaxLaw.Conform
open Lean SourceReading

/-- §7702(d)(2), full attained years measured at the beginning
    of the contract year. The statutory intervals have integer slopes. -/
def corridor (age : Nat) :=
  if age ≤ 40 then 250
  else if age ≤ 45 then 250-7*(age-40)
  else if age ≤ 50 then 215-6*(age-45)
  else if age ≤ 55 then 185-7*(age-50)
  else if age ≤ 60 then 150-4*(age-55)
  else if age ≤ 65 then 130-2*(age-60)
  else if age ≤ 70 then 120-(age-65)
  else if age ≤ 75 then 115-2*(age-70)
  else if age ≤ 90 then 105
  else if age ≤ 95 then 105-(age-90) else 100

structure Snapshot where
  age : Nat
  contractYear : Nat
  cashSurrender : Nat
  netSinglePremium : Nat
  adjustedPremiumsPaid : Nat
  guidelineSingle : Nat
  sumGuidelineLevel : Nat
  deathBenefit : Nat
  mecPaid : Nat
  sevenNetLevelDue : Nat
  deriving Repr, ToJson, FromJson

def cvat (s : Snapshot) := s.cashSurrender ≤ s.netSinglePremium |> decide
def gpt (s : Snapshot) :=
  s.adjustedPremiumsPaid ≤ max s.guidelineSingle s.sumGuidelineLevel &&
    s.deathBenefit*100 ≥ s.cashSurrender*corridor s.age
def overSevenPay (s : Snapshot) := 1 ≤ s.contractYear && s.contractYear ≤ 7 &&
  s.mecPaid > s.sevenNetLevelDue

def refundedForGPT (refund interest daysAfterPeriodEnd : Nat) (withRequiredInterest : Bool) :=
  if withRequiredInterest && daysAfterPeriodEnd ≤ 60 then (refund,interest) else (0,0)

def preventionPremium (premium required endingSurrender : Nat) :=
  if premium ≤ required && endingSurrender = 0 then premium else 0

def recomputeMEC (year : Nat) (benefitReduced nonpayment : Bool) (reinstatedDays : Option Nat) :=
  year ≤ 7 && benefitReduced && !(nonpayment && reinstatedDays.any (· ≤ 90))

def restartMEC (unreflected material minimumSupportOrEarnings qualifiedCOLA : Bool) :=
  unreflected && material && !minimumSupportOrEarnings && !qualifiedCOLA

structure Policy where
  recognizedUnderLocalLaw : Bool
  enteredYYYYMMDD : Nat
  termsCapCashValue : Bool
  snapshots : List Snapshot
  waiverGrantedForReasonableErrorAndRemedialSteps : Bool
  receivedForMEC : Bool
  actuarialInputsAndEntireHistoryVerified : Bool
  deriving Repr, ToJson, FromJson

def viable (x : Policy) :=
  let y := x.enteredYYYYMMDD
  let entered := California.Date.mk (y/10000) (y/100%100) (y%100)
  x.actuarialInputsAndEntireHistoryVerified && entered.valid && entered.year ≤ 2025 &&
    !x.snapshots.isEmpty &&
    x.snapshots.all (fun p => p.contractYear > 0 && p.age ≤ 95)
def valueRoute (p : Policy) := p.termsCapCashValue && p.snapshots.all cvat
def premiumRoute (p : Policy) := p.snapshots.all gpt
def life (p : Policy) := p.recognizedUnderLocalLaw &&
  (valueRoute p || premiumRoute p || p.waiverGrantedForReasonableErrorAndRemedialSteps)
def mec (p : Policy) := life p &&
  (p.receivedForMEC || (p.enteredYYYYMMDD ≥ 19880621 && p.snapshots.any overSevenPay))

def incomeOnFailure (growth : Int) (uniformCharge : Nat) (actual : Option Nat)
    (paid earlier : Nat) (firstFailure : Bool) :=
  let cost := min uniformCharge (actual.getD uniformCharge)
  (growth + cost - paid).toNat + if firstFailure then earlier else 0
def failureDeath (deathPayment netSurrender : Nat) := deathPayment - netSurrender

def definitionLife : Article "US:7702" := ⟨direct viable life⟩
def definitionMEC : Article "US:7702A" := ⟨direct viable mec⟩

structure TestedPolicy where
  corridorPercent : List Nat
  cashValueRoute : Bool
  premiumAndCorridor : Bool
  qualifies : Bool
  sevenPayExceeded : Bool
  modifiedEndowment : Bool
  deriving DecidableEq, Repr, ToJson

def policyResults (p : Policy) : TestedPolicy :=
  ⟨p.snapshots.map (fun x => corridor x.age),valueRoute p,premiumRoute p,
    life p,p.snapshots.any overSevenPay,mec p⟩

def policyTest (p : Policy) : Except String TestedPolicy :=
  if viable p then .ok (policyResults p) else
    .error "Confirm contract terms, age, actuarial quantities, all extrema and any material changes"

def examplePolicy (death paid : Nat) : Policy :=
  ⟨true,20200101,false,[⟨45,6,100000,90000,paid,150000,120000,death,paid,110000⟩],false,false,true⟩

theorem modified_must_be_life (p : Policy) :
    mec p = true → life p = true := by simp only [mec,Bool.and_eq_true]; exact And.left

theorem two_premium_limits :
    life (examplePolicy 214999 110001) = false ∧
    life (examplePolicy 215000 110001) = true ∧
    mec (examplePolicy 215000 110001) = true ∧ mec (examplePolicy 215000 110000) = false := by decide +kernel

theorem reinstatement_excludes :
    recomputeMEC 7 true true (some 90) = false ∧
    recomputeMEC 7 true true (some 91) = true := by decide +kernel

end TaxLaw.Conform
