import TaxLaw.EmployerDeferredCostAndCarry
import TaxLaw.CompensationFromCompany

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan California

def supplementalDeductionRows (q : DeductionYear) : List Finding :=
  let rule := instructionIf true
  let esop := instructionIf q.dividend.isSome
  let date := q.dividend.bind dividendCorporateDate
  let plan := q.pension
  let active := !plan.isEmpty
  let amount := fun (f : UnstabilizedPension → Nat) => amountIf active (plan.map f).sum
  let pension := instructionIf active
  let floor := plan.filter (fun s => !s.alreadyAtRisk)
  [amountIf q.dividend.isSome (currentDividendPaid q),
   esop "Determine applicable dividend.",
   esop "Follow plan provisions.",
   esop "Direct cash to payee.",
   esop "Cash distributed within 90 days after relevant plan close.",
   esop "Participant or beneficiary choice.",
   esop "Cash in permitted manner.",
   esop "Reinvest in qualifying employer securities.",
   esop "Alternatively pay acquisition loan for dividend stock.",
   esop "On assigned shares allocate replacement worth at least dividend same year.",
   esop "ESOP holds on record date.",
   esop "Maintained by payer.",
   esop "Or §409(l)(4) group member.",
   optionalDate date ++ esop "Deduction in corporate year of participant or beneficiary receipt.",
   esop "For reinvestment later of investment and election.",
   esop "For loan take actual use year.",
   esop "Apply statutory safeguards.",
   esop "Treasury may deny avoidance dividends.",
   esop "Distribution alone preserves qualification and transaction protections.",
   esop "Employer stock and plan definitions.",
   esop "Use §409(l).",
   esop "Use §4975(e)(7).",
   esop "Reinvested choice receives §411(a)(1) protection.",
   amountIf true 350000 ++ rule "Annual 2025 pay cap indexed with §401(a)(17).",
   amountIf true q.simple408Payments,
   rule "Deduct SIMPLE for employer year including calendar close.",
   rule "Attribute payments by extended filing deadline.",
   amountIf true q.deferrals ++ rule "Elective deferrals outside employer DC, mixed, ESOP and SEP caps.",
   pension "Apply nonmultiemployer DB rules.",
   amountIf active (deduction404o plan),
   amount annualPensionRoom,
   amount (·.minimumWithoutCorridor),
   amount annualPensionRoom,
   amount (fun p => p.target+p.normal+deductibilityCushion p),
   amount (·.target),
   amount (·.normal),
   amount deductibilityCushion,
   amount (·.assets),
   pension "When not at risk, at-risk target plus normal floors gross total.",
   amountIf (!floor.isEmpty) (floor.map (·.targetIfAtRisk)).sum,
   amountIf (!floor.isEmpty) (floor.map (·.normalIfAtRisk)).sum,
   pension "Apply cushion.",
   amount deductibilityCushion,
   shareIf active (plan.map (·.cushionTargetAfterSmallPlanRule)).sum 2,
   amount (·.cushionGrowth),
   pension "Project later compensation increases.",
   pension "Otherwise use six-year average benefit growth.",
   pension "Retain compensation and §415(b) limits.",
   pension "Covered plan may project future limit increases.",
   pension "Up to 100 participants omit last two years' HCE amendments from cushion basis using later adoption or effect.",
   pension "Aggregate across controlled-group DB plans.",
   amount (·.closureSufficiency) ++ pension "Termination sufficiency floor.",
   pension "Use §430 assumptions without stabilized rates.",
   pension "Apply §430 definitions.",
   pension "CSEC deemed covered using §412(a)(2)(D) minimum."]

def pensionDeductibilityRows (q : DeductionYear) :=
  ordinaryPensionDeductionRows q ++ supplementalDeductionRows q

def mixedPension (current : Nat) : DeductionYear :=
  let db : UnstabilizedPension := ⟨100000,25000,false,104000,26000,100000,0,90000,15000,0⟩
  let empty : Contributions := ⟨[],0,0⟩
  ⟨[db],none,40000,⟨[100000],current,0⟩,empty,[],0,0,[100000],true,false,15000,0,0,22000,
    empty,0,false,[],0,none,true⟩

theorem mixed_limit_switches_above_six_percent :
    (deductionsOnPlans (mixedPension 6000)).map (·.allowable) = some 68000 ∧
    (deductionsOnPlans (mixedPension 6001)).map (·.allowable) = some 53000 ∧
    (deductionsOnPlans {mixedPension 6001 with coveredTitleIV := true}).map (·.allowable) = some 68001 := by decide +kernel

def sharedLoanDividend (replacement : Nat) : DeductionYear :=
  {mixedPension 5000 with
    esopExtraDeductionEligible := true
    esopPrincipal := ⟨[100000],30000,0⟩
    esopInterest := 1350
    dividend := some ⟨true,true,750,.qualifyingLoan ⟨2025,6,30⟩ true replacement⟩}

def stockDeductionsInCalifornia (q : DeductionYear) : Option CompanyGroupLaw.EmployeeStock := do
  let result ← deductionsOnPlans q
  guard (q.esopExtraDeductionEligible || q.dividend.any (·.qualifyingCEmployerStockHeldAtRecordDate))
  let principalAndInterest := result.stockPrincipal + if q.esopExtraDeductionEligible then q.esopInterest else 0
  return ⟨2025,false,true,principalAndInterest,result.dividend⟩

theorem replacement_shares_control_dividend_on_both_returns :
    currentDividendPaid (sharedLoanDividend 749) = 0 ∧
    ((stockDeductionsInCalifornia (sharedLoanDividend 750)).bind CompanyGroupLaw.stateEmployeeStock)
        = some (true,26350,750) ∧
    ((stockDeductionsInCalifornia (sharedLoanDividend 749)).bind CompanyGroupLaw.stateEmployeeStock)
        = some (true,26350,0) := by decide +kernel

open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure EmployeeStockDeductions where
  federalContribution : Nat
  federalDividend : Nat
  californiaContribution : Nat
  californiaDividend : Nat
  deriving Repr, ToJson, DecidableEq

def stockPlanDeductionsRule (k : String) (q : DeductionYear) :
    Option (Resolution EmployeeStockDeductions) := do
  guard (["US:404","24611"].contains k)
  let facts ← stockDeductionsInCalifornia q
  let state ← CompanyGroupLaw.stateEmployeeStock facts
  let out := EmployeeStockDeductions.mk facts.otherwiseEligible404a9 facts.otherwiseEligible404k1
    state.2.1 state.2.2
  return .onlyWhen true out out

theorem stockPlanDeductions_cases (k : String) (q : DeductionYear) (y : EmployeeStockDeductions) :
    resolve (stockPlanDeductionsRule k) q = some y ↔ permits (stockPlanDeductionsRule k) q y :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
