import TaxLaw.MinimumForIndividualEmployer
import TaxLaw.PaymentsOfEmployeeStock
import TaxLaw.AggregatedBenefitsAndCreditLimits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan California

/-- Use unstabilized §430 computations for this year's deduction. The
    minimum and the combined test under (a)(7) have their own input. -/
structure UnstabilizedPension where
  target : Nat
  normal : Nat
  alreadyAtRisk : Bool
  targetIfAtRisk : Nat
  normalIfAtRisk : Nat
  cushionTargetAfterSmallPlanRule : Nat
  cushionGrowth : Nat
  assets : Nat
  minimumWithoutCorridor : Nat
  closureSufficiency : Nat
  deriving Repr, ToJson, FromJson

def deductibilityCushion (p : UnstabilizedPension) :=
  p.cushionTargetAfterSmallPlanRule/2+p.cushionGrowth

def annualPensionRoom (p : UnstabilizedPension) :=
  let withRisk := if p.alreadyAtRisk then 0 else p.targetIfAtRisk+p.normalIfAtRisk
  let ordinary := p.target+p.normal+deductibilityCushion p
  max (max withRisk ordinary-p.assets) p.closureSufficiency

def deduction404o (years : List UnstabilizedPension) :=
  max (years.map annualPensionRoom).sum (years.map (·.minimumWithoutCorridor)).sum

structure MultiDeductible where
  section412Minimum : Nat
  levelUnfundedOrNormalAndTenYear : Nat
  fullFundingLimit : Nat
  liability : Nat
  assets : Nat
  validAmendmentElectionCaps : Option (Nat × Nat)
  deriving Repr, ToJson, FromJson

def multiemployerDeduction (p : MultiDeductible) :=
  let f := p.fullFundingLimit
  let ordinary := min f (max p.section412Minimum p.levelUnfundedOrNormalAndTenYear)
  let elected := (p.validAmendmentElectionCaps.map (fun a => min a.1 a.2)).getD ordinary
  max (14*p.liability/10-p.assets) (if f == 0 then elected else ordinary)

inductive PlanDividendReceipt where
  | cash (paid : Date)
  | through (paidToPlan close paid : Date)
  | choiceToReinvest (elected invested : Date)
  | qualifyingLoan (repaid : Date) (allocated : Bool) (replacementValue : Nat)
  deriving Repr, ToJson, FromJson

structure EmployeePlanDividend where
  qualifyingCEmployerStockHeldAtRecordDate : Bool
  bonaFideAndCompliesWithTerms : Bool
  amount : Nat
  received : PlanDividendReceipt
  deriving Repr, ToJson, FromJson

def dividendCorporateDate (x : EmployeePlanDividend) : Option Date := do
  guard (x.qualifyingCEmployerStockHeldAtRecordDate && x.bonaFideAndCompliesWithTerms)
  match x.received with
  | .cash d => guard d.valid; return d
  | .through p c d =>
    guard (p.valid && c.valid && d.valid && p.stamp ≤ c.stamp &&
      p.stamp ≤ d.stamp && d.stamp ≤ (Statute.plusDays 90 c).stamp)
    return d
  | .choiceToReinvest e i =>
    guard (e.valid && i.valid)
    return if e.stamp > i.stamp then e else i
  | .qualifyingLoan d assigned n =>
    guard (d.valid && (!assigned || x.amount ≤ n))
    return d

structure DeferredLaborCost where
  amount : Nat
  vacationPay : Bool
  payment : Option Date
  yearOfInclusion : Option Nat
  welfare419 : Bool
  contractor : Bool
  multipleEmployees : Bool
  separateAccounts : Bool
  deriving Repr, ToJson, FromJson

def laborCostsNow (c : DeferredLaborCost) :=
  let due := if c.vacationPay && !c.contractor then c.payment.any Date.valid2025
    else c.yearOfInclusion == some 2025 && (c.contractor || !c.multipleEmployees || c.separateAccounts)
  if !c.welfare419 && due then c.amount else 0

structure DeductionYear where
  pension : List UnstabilizedPension
  multi : Option MultiDeductible
  previouslyUndeductedAndCurrentPension : Nat
  dc : Contributions
  sep : Contributions
  additionalSEPOnlyPay : List Nat
  overlapSEPReduction : Nat
  requiredSimple401k : Nat
  totalUniqueBeneficiaryPay : List Nat
  commonDBAndDC : Bool
  coveredTitleIV : Bool
  combinedMinimum : Nat
  excess415InDC : Nat
  simple408Payments : Nat
  deferrals : Nat
  esopPrincipal : Contributions
  esopInterest : Nat
  esopExtraDeductionEligible : Bool
  deferredLabor : List DeferredLaborCost
  otherPaymentsDeductibleNow : Nat
  dividend : Option EmployeePlanDividend
  allTermsAndTimingVerified : Bool
  deriving Repr, ToJson, FromJson

def employerMoney (x : Contributions) := x.currentEmployerContributions + x.priorEmployerOverage

def pensionPlanRoom (x : DeductionYear) :=
  (x.multi.map multiemployerDeduction).getD (deduction404o x.pension)

def sixPercentShelter (x : DeductionYear) :=
  let earnings := x.dc.evaluatedCompensationByBeneficiary ++ x.additionalSEPOnlyPay
  6*(earnings.map (min 350000)).sum/100

def mixedDollarCap (x : DeductionYear) :=
  max (employerCap ⟨x.totalUniqueBeneficiaryPay,0,0⟩)
    (min x.previouslyUndeductedAndCurrentPension x.combinedMinimum)

def currentDividendPaid (x : DeductionYear) :=
  let selected := x.dividend.filter (fun d => (dividendCorporateDate d).any Date.valid2025)
  (selected.map (·.amount)).getD 0

structure CorporatePensionLimits where
  sep : Nat
  dcLimit : Nat
  allowedBeforeMixed : Nat
  mixedApplies : Bool
  blockedByMixed : Nat
  stockPrincipal : Nat
  dividend : Nat
  allowable : Nat
  carry : Nat
  deriving DecidableEq

/-- DC beneficiary pay includes all participants for the 6% test. Use
    a separate count if a SEP covers additional participants. -/
def deductionsOnPlans (x : DeductionYear) : Option CorporatePensionLimits := do
  guard (x.allTermsAndTimingVerified && (x.multi.isNone || x.pension.isEmpty))
  let ordinaryESOP := if x.esopExtraDeductionEligible then 0 else employerMoney x.esopPrincipal+x.esopInterest
  let sep := (deduction x.sep).allowed
  guard (x.overlapSEPReduction ≤ sep && x.excess415InDC ≤ employerMoney x.dc + ordinaryESOP)
  let dcLimit := max (employerCap x.dc) x.requiredSimple401k - x.overlapSEPReduction
  let ordinaryDC := employerMoney x.dc + ordinaryESOP - x.excess415InDC
  let paid := ordinaryDC + employerMoney x.sep
  let dc := min ordinaryDC dcLimit + sep
  let db := min x.previouslyUndeductedAndCurrentPension (pensionPlanRoom x)
  let shelter := sixPercentShelter x
  let mixed := !x.coveredTitleIV && x.multi.isNone && x.commonDBAndDC && paid > shelter
  let excess := if mixed then db+(dc-shelter) - mixedDollarCap x else 0
  let stock := if x.esopExtraDeductionEligible then (deduction x.esopPrincipal).allowed else 0
  let interest := if x.esopExtraDeductionEligible then x.esopInterest else 0
  let normalAllowed := db+dc-excess
  let carry := x.previouslyUndeductedAndCurrentPension + paid - normalAllowed +
    (if x.esopExtraDeductionEligible then employerMoney x.esopPrincipal-stock else 0)
  let dividend := currentDividendPaid x
  return ⟨sep,dcLimit,db+dc,mixed,excess,stock,dividend,normalAllowed + stock + interest +
    x.deferrals + x.simple408Payments+(x.deferredLabor.map laborCostsNow).sum+
    x.otherPaymentsDeductibleNow+dividend,carry⟩
end TaxLaw.CorporateEarningsLaw
