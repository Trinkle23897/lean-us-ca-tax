import TaxLaw.UnemploymentContributions

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure BenefitCostYear where
  totalCompensation : Nat
  interestOnAdvances : Nat
  federallyReimbursable : Nat
  reimbursingEmployers : Nat
  unlimitedRemuneration : Nat
  deriving Repr, ToJson, FromJson

def costRateTenths (v : BenefitCostYear) :=
  let cost := v.totalCompensation-v.federallyReimbursable-v.reimbursingEmployers+v.interestOnAdvances
  1000*cost/v.unlimitedRemuneration

structure UIAdvances where
  consecutiveJanuaryBalances : Nat
  unpaidNovember10 : Nat
  priorContributions : Nat
  employeeContributionsBenefitsOnly : Nat
  priorFederalUncappedWages : Nat
  priorStateTaxBase : Nat
  fiveYearsBenefitsThroughSecondPrevious : Nat
  stateAverageWage : Nat
  federalAverageWage : Nat
  timelyWaiverOfFifthYearAdjustment : Bool
  tradeAgreementMissing : Bool
  tradeAgreementUnfulfilled : Bool
  priorReductionBP : Nat
  noEffortReduction : Bool
  noSolvencyReduction : Bool
  currentContributions : Nat
  unlimitedCurrentBase : Nat
  priorFiveCostYears : List BenefitCostYear
  balanceSeptember30 : Nat
  balanceThreeYearsAgo : Nat
  oldPartialCreditsTenthPoints : Nat
  qualifies1202b8B : Bool
  paidInYearThroughNovember9 : Nat
  automaticOffset901 : Nat
  advancesInThatYear : Nat
  potentialAdditionalTax : Nat
  sufficientToPayBenefits : Bool
  qualifyingSolvencyIncrease : Nat
  approvedExclusion : Bool
  approvedCap : Bool
  deriving Repr, ToJson, FromJson

def usableCostYears (r : UIAdvances) :=
  r.priorFiveCostYears.length==5 && r.priorFiveCostYears.all (fun y =>
    y.unlimitedRemuneration>0 && y.federallyReimbursable+y.reimbursingEmployers≤y.totalCompensation)

def costRateMet (r : UIAdvances) :=
  usableCostYears r && r.unlimitedCurrentBase>0 &&
  5000*r.currentContributions ≥ r.unlimitedCurrentBase*(r.priorFiveCostYears.map costRateTenths).sum

def meetsCap (r : UIAdvances) :=
  r.noEffortReduction && r.noSolvencyReduction && costRateMet r && r.balanceSeptember30≤r.balanceThreeYearsAgo

def repaidStateLoans (r : UIAdvances) :=
  r.paidInYearThroughNovember9-r.automaticOffset901≥r.potentialAdditionalTax+r.advancesInThatYear &&
    r.sufficientToPayBenefits && r.qualifyingSolvencyIncrease≥r.potentialAdditionalTax

def roundsToTenthPercent (n d : Nat) := 10*((2000*n+d)/(2*d))

def projectedAddOn (r : UIAdvances) : Option Nat := do
  if r.consecutiveJanuaryBalances<3 || r.unpaidNovember10==0 then return 0
  if r.consecutiveJanuaryBalances≤4 || r.timelyWaiverOfFifthYearAdjustment then
    let a := r.federalAverageWage
    let b := r.priorFederalUncappedWages
    guard (a>0 && b>0)
    let n := 27*7000*b - r.priorContributions*1000*a
    return roundsToTenthPercent (n*r.stateAverageWage) (7000*1000*a*b)
  let d := r.priorStateTaxBase
  guard (d>0)
  let contributions := r.priorContributions +
    if 1000*r.priorContributions≥27*d then r.employeeContributionsBenefitsOnly else 0
  let cost := max (27*5*d) (1000*r.fiveYearsBenefitsThroughSecondPrevious)
  return roundsToTenthPercent (cost-5000*contributions) (5000*d)

/-- Illustrative statutory determination. The filed return always uses the
    Secretary's final rates as published on the year's Schedule A. -/
def projectedReductionBP (r : UIAdvances) : Option Nat := do
  let trade := if r.tradeAgreementMissing || r.tradeAgreementUnfulfilled then 45 else 0
  if r.unpaidNovember10==0 || (repaidStateLoans r && r.approvedExclusion) then return trade
  let ordinary := 30*(r.consecutiveJanuaryBalances-1) + (← projectedAddOn r)
  let limit := max r.priorReductionBP 60
  let partialYear := !meetsCap r && r.qualifies1202b8B && r.noEffortReduction && r.noSolvencyReduction
  let reduction := 10*(r.oldPartialCreditsTenthPoints + if partialYear then 1 else 0)
  let amount := if meetsCap r && r.approvedCap then min ordinary limit
    else ordinary - min (ordinary-limit) reduction
  return amount+trade

structure FUTACredit where
  employer : FUTAReturn
  reviewStateCertificate : Option UIAdvances
  deriving Repr, ToJson, FromJson

def employerCreditRows (x : FUTACredit) : TradeRows :=
  let q := x.employer
  let accounts := q.accounts
  let summary := employer940 q
  let cents := fun (f : Payroll.FUTA → Nat) =>
    ratioIf summary.isSome ((summary.map (fun v => f v.liability)).getD 0) 100
  let r := x.reviewStateCertificate
  let n := fun (f : UIAdvances → Nat) => (r.map f).getD 0
  let years := n (·.consecutiveJanuaryBalances)
  let unpaid := n (·.unpaidNovember10)>0
  let waiver := r.any (·.timelyWaiverOfFifthYearAdjustment)
  let B := unpaid && years≥3 && (years≤4 || waiver)
  let C := unpaid && years≥5 && !waiver
  let trade := r.any (fun u => u.tradeAgreementMissing || u.tradeAgreementUnfulfilled)
  let contrib := n (·.priorContributions)
  let base := n (·.priorStateTaxBase)
  let uncapped := n (·.priorFederalUncappedWages)
  let costs := n (·.fiveYearsBenefitsThroughSecondPrevious)
  let bp := (r.bind projectedAddOn).getD 0
  let before := (accounts.map eligiblePredecessor).sum
  [[cents (·.creditCents),checkIf summary.isNone "Reconcile wage and fund bases"],
   [ratioIf summary.isSome (accounts.map stateUITimely).sum 100],[cents (·.lateAllowedCents)],
   [ratioIf summary.isSome (accounts.map (·.correctedTimelyWrongFundCents)).sum 100],
   [traceIf q.noTrusteeFaultTitle11 "Allow full late credit"],[cents (·.experienceCents)],[cents (·.limitCents)],
   [cents (·.creditReductionCents),ratioIf ((r.bind projectedReductionBP).isSome)
       ((r.bind projectedReductionBP).getD 0) 10000],
   [ratioIf (unpaid && years≥2) 30 10000],[ratioIf (unpaid && years>2) (30*(years-2):Nat) 10000],
   [ratioIf B bp 10000],[ratioIf B (27*7000) (1000*n (·.federalAverageWage))],
   [ratioIf B contrib uncapped],[ratioIf C bp 10000],[ratioIf C (max (5*base*27) (1000*costs):Nat) (5000*base)],
   [ratioIf C contrib base],[traceIf waiver "Use B adjustment"],
   [traceIf trade "Trade Act default"],[traceIf (r.any (·.tradeAgreementMissing)) "No agreement"],
   [traceIf (r.any (·.tradeAgreementUnfulfilled)) "Not fulfilled"],[ratioIf trade 45 10000],
   [ratioIf summary.isSome 6 100],
   [valueIf summary.isSome ((summary.map (·.caWagesForReduction)).getD 0),
    valueIf summary.isSome ((summary.map (·.virginIslandsWagesForReduction)).getD 0)],
   [traceIf (r.isSome && !unpaid) "No advance balance on November 10"],
   [traceIf (B||C) "Compute average contribution rate"],[valueIf (B||C) contrib],
   [valueIf B uncapped],[valueIf C base],[valueIf (C && 1000*contrib≥27*base) (n (·.employeeContributionsBenefitsOnly))],
   [ratioIf C costs (5*base)],[ratioIf C costs 5],[valueIf C base],[ratioIf (B||C) bp 10000],
   [traceIf (B||C) "March 31 figures, report before May 1, certify before June 1"],
   [traceIf (before>0) "Apply total credit limit"],[traceIf (before>0) "Qualifying successor"],
   [traceIf (before>0) "Predecessor not employer"],[ratioIf (before>0) before 100]]

def limitOfStateCreditRows (x : FUTACredit) : TradeRows :=
  let r := x.reviewStateCertificate
  let yes := r.isSome
  let n := fun (f : UIAdvances → Nat) => (r.map f).getD 0
  let cap := r.any meetsCap
  let limit := max 60 (n (·.priorReductionBP))
  let costs := (r.map (·.priorFiveCostYears)).getD []
  let amount := fun f => traceIf yes "Each cost year" :: costs.map (fun y => valueIf true (f y:Nat))
  let repay := r.any repaidStateLoans
  let solvency := n (·.qualifyingSolvencyIncrease)
  let potential := n (·.potentialAdditionalTax)
  [[ratioIf cap limit 10000],[ratioIf cap (n (·.priorReductionBP)) 10000],[ratioIf cap 60 10000],
   [traceIf cap "Meets statutory cap tests"],[traceIf (r.any (·.noEffortReduction)) "No tax effort reduction"],
   [traceIf (r.any (·.noSolvencyReduction)) "No solvency reduction"],[traceIf (r.any costRateMet) "Cost test met"],
   [valueIf yes (n (·.balanceThreeYearsAgo))],[traceIf (cap && r.any (·.approvedCap)) "Exclude capped year from sequence"],
   [ratioIf yes (n (·.currentContributions)) (n (·.unlimitedCurrentBase))],
   [valueIf yes (n (·.currentContributions))],[valueIf yes (n (·.unlimitedCurrentBase))],
   [traceIf yes "Compute net benefit costs"],[ratioIf (r.any usableCostYears) (costs.map costRateTenths).sum 5000],
   amount (fun y => y.totalCompensation+y.interestOnAdvances),amount (·.unlimitedRemuneration),
   [traceIf yes "Exclude reimbursements"],amount (·.federallyReimbursable),amount (·.reimbursingEmployers),
   [traceIf yes "Employer repays actual costs"],amount costRateTenths,[traceIf yes "Supply required information"],
   [traceIf yes "Apply statutory definitions"],[countIf yes (n (·.oldPartialCreditsTenthPoints))],
   [traceIf (!cap && r.any (fun t => t.noEffortReduction && t.noSolvencyReduction && t.qualifies1202b8B)) "Partial reduction"],
   [ratioIf yes limit 10000],[traceIf (repay && r.any (·.approvedExclusion)) "Exclude credit reduction for this year"],
   [traceIf repay "Repayment, adequacy and solvency tests"],
   [valueIf yes (Int.ofNat (n (·.paidInYearThroughNovember9)-n (·.automaticOffset901)))],
   [valueIf yes potential],[valueIf yes (n (·.advancesInThatYear))],
   [traceIf (r.any (·.sufficientToPayBenefits)) "Adequate fund"],[valueIf (yes && solvency≥potential) solvency],
   [traceIf yes "Repayment definitions"],[valueIf yes potential],[valueIf yes (n (·.automaticOffset901))],
   [traceIf yes "Required state reports"],[traceIf (x.employer.accounts.any (fun v => v.experience.facts.cpeoForWorksite))
     "Worksite contributions creditable to CPEO"]]

def creditUIRows (x : FUTACredit) := employerCreditRows x ++ limitOfStateCreditRows x

def filing940Rule (k : String) (q : FUTAReturn) : Option (Resolution FUTABalance) := do
  guard (["US:3301","US:3302","US:3303","US:3306"].contains k)
  let r ← employer940 q
  return .onlyWhen true r r

theorem filing940_exact (k : String) (q : FUTAReturn) (r : FUTABalance) :
    resolve (filing940Rule k) q = some r ↔ permits (filing940Rule k) q r :=
  prescribed_effect _ _ _

def experienceCA : StateExperience := {
  facts := ⟨true,3,false,false,.pool true,0,7000,340,false,true⟩,
  generalApproval3304 := true,certifiedHighestRateBP := 620,prohibitsRequiredRelief := true}

def monthlyUI : EmployerPayPeriod := {
  services := {employer := ⟨.ordinary,⟨12000,20⟩,⟨0,0⟩⟩},
  wages := [(.regular,3900),(.qualifiedDeferral,100),(.healthSaving106d,125)],
  sourceState := .california,authorizedDeductionAndRemittance := 330}

def california940 (late : Nat) : FUTAReturn := {
  workers := [⟨1,0,[monthlyUI,monthlyUI,monthlyUI]⟩],
  accounts := [{
    state := .california,wageBaseSubjectToUI := 7000,experience := experienceCA,
    timelyCents := 23800-late,lateCents := late}]}

theorem california_form940_matches_prior :
    (employer940 (california940 0)).map (·.liability) = (Payroll.form940 (Payroll.paidCA 12000 340)).toOption ∧
    (employer940 (california940 0)).map (·.dueCents) = some 12600 := by decide +kernel

theorem late_futa_payment_loses_one_tenth :
    (employer940 (california940 10000)).map (·.dueCents) = some 13600 ∧
    (employer940 {(california940 10000) with noTrusteeFaultTitle11 := true}).map (·.dueCents) = some 12600 :=
  by decide +kernel

theorem successor_respects_prior_wage_limit :
    firstWages ⟨2,6000,[monthlyUI,monthlyUI]⟩ = [(.california,1000),(.california,0)] := by decide +kernel

theorem exact_half_coverage :
    uiGross {monthlyUI with mixedPeriodUnits := some (2,2)} = 4000 ∧
    uiGross {monthlyUI with mixedPeriodUnits := some (1,2)} = 0 := by decide +kernel

theorem temporary_farm_eligibility :
    let farm : ServiceForUI := {employer := ⟨.agriculture,⟨20000,0⟩,⟨0,0⟩⟩}
    employment3306 farm = true ∧ employment3306 {farm with temporaryFarmImmigrant := true} = false :=
  by decide +kernel

inductive EmployerFUTAQuestions where
  | charge (facts : FUTAReturn)
  | credit (facts : FUTACredit)
  | experience (facts : StateExperience)
  | work (facts : UnemploymentPeriod)
  | deemed (facts : EmployerPayPeriod)
  | immunity (facts : ServiceForUI)
  | citation (facts : Nat)
  deriving Repr, ToJson, FromJson

def employerFutaPlan : EmployerFUTAQuestions → Plan TradeEffect
  | .charge x => ⟨"US:3301",employerFUTARows x⟩
  | .credit x => ⟨"US:3302",creditUIRows x⟩
  | .experience x => ⟨"US:3303",experienceRows x⟩
  | .work x => ⟨"US:3306",unemploymentBaseRows x⟩
  | .deemed x => ⟨"US:3307",deemedUIGross x⟩
  | .immunity x => ⟨"US:3308",limitedImmunity x⟩
  | .citation x => ⟨"US:3311",futaTitleRows x⟩

abbrev employerFutaRule := readPlan employerFutaPlan
theorem employerFuta_cases (k : String) (x : EmployerFUTAQuestions) (v : Judgments TradeEffect) :
    resolve (employerFutaRule k) x = some v ↔ permits (employerFutaRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
