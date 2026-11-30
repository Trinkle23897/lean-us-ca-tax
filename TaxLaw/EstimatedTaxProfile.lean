import TaxLaw.DatedIndividualReturns
import TaxLaw.DeductibleExpenses

namespace TaxLaw.IncomeDeductionsLaw
open Lean Payments CodeConstructionLaw

inductive Taxpayer6654 where
  | individual
  | nonresident6072c
  | estate (endBeforeTwoYearsFromDecedentDeath : Bool)
  | trust (endBeforeTwoYears ownedByDecedent residuaryOrPrimary noEstimateUnder511OrFoundation : Bool)
  deriving DecidableEq, Repr, ToJson, FromJson

def fiduciary6654 : Taxpayer6654 → Bool
  | .estate .. | .trust .. => true
  | _ => false

def estateWaiver : Taxpayer6654 → Bool
  | .estate withinPeriod => withinPeriod
  | .trust withinPeriod wholly beneficiary exempt => exempt || (withinPeriod && wholly && beneficiary)
  | _ => false

structure Components6654 where
  chapter1 : Nat
  included143m : Nat
  chapter2 : Nat
  chapter2A : Nat
  additionalWageMedicareNotWithheld : Nat
  creditsPartIVExcluding31 : Nat
  wageCredit31 : Nat
  otherCredit31 : Nat
  deriving Repr,ToJson,FromJson

def beforeWithholding (b : Components6654) :=
  b.chapter1-b.included143m+b.chapter2+b.chapter2A+b.additionalWageMedicareNotWithheld-
    b.creditsPartIVExcluding31
def credit31 (b : Components6654) := b.wageCredit31+b.otherCredit31

structure EarlyRelief where
  unusualCircumstancesAgainstEquityDetermined : Bool
  allowedCasualtyReliefCents : Nat
  retirementAge : Option Nat
  becameDisabled : Bool
  eventYear : Nat
  secretaryFoundReasonableCauseWithoutWillfulNeglect : Bool
  deriving Repr,ToJson,FromJson

def olderRetirement (v : EarlyRelief) := v.retirementAge.any fun a => a≥62
def recentEvent (v : EarlyRelief) := v.eventYear==2024 || v.eventYear==2025
def reliefOnRetirement (v : EarlyRelief) :=
  (olderRetirement v || v.becameDisabled) && recentEvent v &&
    v.secretaryFoundReasonableCauseWithoutWillfulNeglect

def netCharge (cents : Nat) (v : EarlyRelief) :=
  if reliefOnRetirement v then 0
  else cents-(if v.unusualCircumstancesAgainstEquityDetermined then v.allowedCasualtyReliefCents else 0)

theorem partial_or_total_waiver (cents : Nat) (v : EarlyRelief) :
    netCharge cents v ≤ cents ∧ (reliefOnRetirement v → netCharge cents v = 0) := by
  by_cases h : reliefOnRetirement v <;> simp [netCharge,h]

structure FullTaxYear where
  opened : Date
  twelveMonths : Bool
  person : Taxpayer6654
  separate : Bool
  amounts : Components6654
  prior : Option Prior
  totalGross : Nat
  farmFishGross : Nat
  priorGross : Nat
  priorFarmFish : Nat
  election : PeriodElection
  deposits : List SALT.Deposit
  relief : EarlyRelief
  cfcAnnualizationElection : Bool
  period : Nat
  deriving Repr,ToJson,FromJson

def currentHarvest (x : FullTaxYear) := qualifiedHarvest x.totalGross x.farmFishGross
def priorHarvest (x : FullTaxYear) :=
  x.prior.any Prior.filed && qualifiedHarvest x.priorGross x.priorFarmFish
def harvest (x : FullTaxYear) := currentHarvest x || priorHarvest x
def calendarYear (x : FullTaxYear) :=
  x.opened == (California.Date.mk 2025 1 1) && x.twelveMonths
def amountsKnown (x : FullTaxYear) :=
  x.amounts.included143m ≤ x.amounts.chapter1 && x.farmFishGross ≤ x.totalGross &&
    x.priorFarmFish ≤ x.priorGross &&
    x.election.withholding.all (fun w => w.wages == x.amounts.wageCredit31)
def ordinaryEstimates (x : FullTaxYear) :=
  !harvest x && x.person != Taxpayer6654.nonresident6072c
def firstSlot (x : FullTaxYear) :=
  if harvest x then 4 else if ordinaryEstimates x then 1 else 2
def validSlot (x : FullTaxYear) :=
  firstSlot x ≤ x.period && x.period ≤ 4
def yearEstimate (x : FullTaxYear) : Settlement :=
  let n := beforeWithholding x.amounts
  settle .federal x.separate 0 n n (Additions.deposits x.prior (credit31 x.amounts) x.deposits)

def harvestDue (x : FullTaxYear) :=
  if (yearEstimate x).exemptFromInstallments then 0
  else farmerAnnual .federal x.separate 0 (beforeWithholding x.amounts) x.prior

def statutorySchedule (x : FullTaxYear) :=
  let amount := (yearEstimate x).requiredCentsBeforeWithholding
  if harvest x then Four.mk 0 0 0 (harvestDue x)
  else if ordinaryEstimates x then installments .federal amount
  else fromThree amount
def schedule6654 (x : FullTaxYear) : Option Four := do
  guard (calendarYear x && amountsKnown x && !estateWaiver x.person &&
    !(harvest x && x.person == Taxpayer6654.nonresident6072c))
  let ordinary := statutorySchedule x
  let some tax := x.election.annualTaxDollars | return ordinary
  guard (!harvest x && tax.last == beforeWithholding x.amounts)
  -- For a §6072(c) alien column (a) is skipped, (b) uses 45%.
  return season ordinary (targets .federal tax)

def itemAt (v : Four) (i : Nat) := (asFour v)[i-1]?.getD 0
def beforeSlot (v : Four) (i : Nat) := ((asFour v).take (i-1)).sum
def regularPenalty6654 (x : FullTaxYear) : Option DatedPenalty := do
  guard (ordinaryEstimates x && (schedule6654 x).isSome && validSlot x)
  penaltyByDate .federal (yearEstimate x) (credit31 x.amounts) x.deposits x.election

def heldThrough (x : FullTaxYear) (deadline : Date) :=
  let xs := (withEvents .federal (credit31 x.amounts) x.election.withholding).getD []
  ((xs.filter (fun p => p.day.stamp ≤ deadline.stamp)).map Additions.Event.cents).sum

def paidBeforeDeadline (x : FullTaxYear) (deadline : Date) :=
  let latest := if deadline.stamp == 20250615 then California.Date.mk 2025 6 16 else deadline
  let payments := (x.deposits.filter (fun d => d.on.stamp ≤ latest.stamp)).map SALT.Deposit.amount
  let settled := x.election.filedAndSettled.any fun day => day.stamp ≤ latest.stamp
  let whole := payments.sum + (if settled then (yearEstimate x).balanceDueDollars else 0)
  100*whole + heldThrough x latest

def prior951 (slot : Nat) := if slot ≤ 2 then 2023 else 2024
def sampleYear : FullTaxYear :=
  ⟨⟨2025,1,1⟩,true,.individual,false,⟨18000,0,0,0,0,120,1000,0⟩,
    some ⟨true,true,true,150001,11000,300⟩,125000,0,115000,0,
    ⟨some ⟨100,12000,14500,17880⟩,none,some ⟨2026,2,2⟩⟩,
    [⟨⟨2025,6,16⟩,4000⟩],⟨false,0,none,false,0,false⟩,false,2⟩

theorem prior_agi_and_first_catch_up :
    (yearEstimate sampleYear).requiredCentsBeforeWithholding = 1210000 ∧
    schedule6654 sampleYear = some ⟨2250,537750,367500,302500⟩ :=
  by decide +kernel
end TaxLaw.IncomeDeductionsLaw
