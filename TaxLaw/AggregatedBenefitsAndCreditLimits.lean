import TaxLaw.PensionAndChurchAdditions
import TaxLaw.QualificationThroughCoverage

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw

structure GovernmentCreditCost where
  service : Service
  kind : ServiceType
  duplicateBenefit : Bool
  priorNonqualifiedMonths : Nat
  purchasedMonths : Nat
  participationMonths : Nat
  transfer403Or457 : Bool
  passedBenefitOrAdditionTest : Bool
  deriving Repr, ToJson, FromJson

def unqualifiedMonths (p : GovernmentCreditCost) :=
  p.priorNonqualifiedMonths + if unqualified (p.kind,p.duplicateBenefit) then p.purchasedMonths else 0

def permittedServicePurchase (p : GovernmentCreditCost) :=
  permissive p.service && p.passedBenefitOrAdditionTest &&
    (p.transfer403Or457 || fiveYears (unqualifiedMonths p,p.participationMonths))

structure AggregatedPlanLimits where
  definedBenefit : Option BenefitCeiling
  annualAccount : Option AdditionInputs
  publicService : Option GovernmentCreditCost := none
  qualifiedGovernmentExcess : Bool := false
  qualifiedCostArrangement : Bool := false
  repay : Option Repay := none
  deriving Repr, ToJson, FromJson

def planLimitsPass (x : AggregatedPlanLimits) : Option Bool := do
  guard (x.definedBenefit.isSome || x.annualAccount.isSome || x.publicService.isSome)
  let db ← match x.definedBenefit with
    | some b => (annualBenefitFailure b).map (· == 0)
    | none => some true
  let dc ← match x.annualAccount with
    | some a => (measuredAnnualAdditions a).map (fun m => m.excessContributions+m.excessGratuitous == 0)
    | none => some true
  return db && dc && x.publicService.all permittedServicePurchase

def indexedAndCombinedLimits (x : AggregatedPlanLimits) : List Finding :=
  let rule := instructionIf true
  let cola := instructionIf x.qualifiedCostArrangement
  let publicExtra := instructionIf x.qualifiedGovernmentExcess
  let ps := x.publicService
  let purchase := instructionIf ps.isSome
  let transfer := instructionIf (ps.any (·.transfer403Or457))
  [rule "Adjust annually.",
   amountIf true 280000,
   optionalAmount (x.definedBenefit.bind (·.postSeparationAdjustedAverage)),
   amountIf true 70000,
   rule "Apply regulatory COLA.",
   rule "Compare statutory base and price index.",
   rule "Measure through prior September quarter.",
   rule "Follow Social Security adjustment procedures.",
   rule "Identify base periods.",
   rule "DB base July 2001 quarter.",
   rule "From 1995 separations use preceding July quarter for compensation.",
   rule "Earlier separations use preceding October quarter.",
   rule "DC base July 2001 quarter.",
   amountIf true 5000 ++ rule "Round DB increase down in increments.",
   amountIf true 1000 ++ rule "Round DC increase down in increments.",
   rule "Former combined plans limitation repealed.",
   rule "Aggregate employer plans by category.",
   rule "Combine DB including terminated plans.",
   rule "Combine DC including terminated plans.",
   rule "Multiemployer coordination.",
   rule "Do not pool multiemployer for other plan compensation test.",
   rule "Test each multiemployer separately.",
   instructionIf (planLimitsPass x == some false) "Disqualify as prescribed until excess eliminated. Terminated plans last.",
   ratioIf true 1 2 ++ rule "Substitute more than 50% for §1563(a)(1) 80% test in §414(b),(c).",
   rule "Regulatory alternatives permitted where records unavailable before later of 1976 and first plan year.",
   rule "Treasury implementation regulations.",
   rule "Include specified retirement vehicles.",
   rule "§401(a) qualified trust exempt under §501.",
   rule "§403(a) annuity.",
   rule "§403(b) contract.",
   rule "SEP.",
   cola "Qualified living-cost arrangement.",
   cola "Direct employee contributions excluded from additions.",
   cola "Transferred and tested employer amount generates employee-derived benefit. No DC retest.",
   cola "Meet adjustment, access and Treasury requirements.",
   cola "Adjust this plan or separate §412 plan.",
   cola "Check all regulatory and statutory conditions.",
   cola "Permitted adjustment formula.",
   cola "Post-annuity inflation only.",
   cola "Prescribed average index. May guarantee 3% of unadjusted benefit.",
   cola "Equal elective terms including both statutory election years.",
   cola "Earliest retirement age irrespective of separation.",
   cola "Separation year.",
   cola "No finding of discriminatory participation pattern.",
   cola "No eligible key employee.",
   cola "Exclude officer-only key employee if plan not top-heavy.",
   instructionIf (x.repay.any ignoredRepayment) "Disregard repayment including interest of qualifying refunded service contributions.",
   rule "Attribute §403(b) to participant-controlled employers. Treat employer SEP as DC addition.",
   rule "Count individual medical account contribution solely against DC dollar limit.",
   rule "Require separate individual account.",
   rule "Part of pension or annuity plan.",
   rule "§401(h) benefits only for participant, spouse and dependents.",
   publicExtra "Exclude benefits from limit. Plan or sole-purpose trust income exempt under §115.",
   publicExtra "Apply separate participant tax rules.",
   publicExtra "Determine inclusion year.",
   publicExtra "Determine character upon inclusion.",
   publicExtra "Use nonqualified deferral plan of taxable corporation.",
   publicExtra "Isolate excess portion.",
   publicExtra "Sole purpose to provide otherwise barred benefit.",
   publicExtra "No direct or indirect deferral election.",
   publicExtra "No payment from regular governmental trust except sole-purpose trust.",
   instructionIf (ps.any permittedServicePurchase) "Purchased service passes." ++ instructionIf (ps.any (fun p => !permittedServicePurchase p)) "Purchase fails service test.",
   purchase "May test all resulting accrued benefits as DB.",
   purchase "Alternatively test all contributions as annual DC additions.",
   purchase "Special adjustments for permissive credit.",
   purchase "Purchase alone cannot fail early reduction.",
   purchase "Purchase alone cannot fail compensation percentage.",
   purchase "Require permissive service.",
   instructionIf (ps.any (fun p => permissive p.service)) "Eligible permissive service.",
   purchase "Recognized for benefit.",
   purchase "Credit previously unavailable.",
   optionalAmount (ps.map (fun p => p.service.necessaryToFundBenefit)) ++ purchase "Voluntary required additional amount no greater than funding cost.",
   purchase "Include nonworking periods or increased prior benefit.",
   instructionIf (ps.any (fun p => !p.transfer403Or457 && !fiveYears (unqualifiedMonths p,p.participationMonths))) "Nonqualified service limit failed.",
   countIf ps.isSome ((ps.map unqualifiedMonths).getD 0) ++ purchase "At most five nonqualified years.",
   countIf ps.isSome ((ps.map (·.participationMonths)).getD 0) ++ purchase "Require five years participation before nonqualified credit.",
   instructionIf (ps.any (fun p => unqualified (p.kind,p.duplicateBenefit))) "Nonqualified service.",
   purchase "Civilian government including specified leave except refund repayment.",
   purchase "Eligible elementary and secondary schools including leave.",
   purchase "Government employee associations.",
   purchase "Recognized military service other than §414(u).",
   purchase "Duplicate benefit converts first three classes to nonqualified.",
   transfer "Direct §403(b) or §457 transfer regardless of common employer.",
   transfer "Omit five-year limits when classifying transfer.",
   transfer "Apply receiving governmental distribution rules."]

def shortWorkingHistory : BenefitCeiling :=
  {straightLifeAnnual := 60000, actualRetirementPayout := 60000, everInEmployerDCPlan := false,
   compensationConsecutiveYears := [170000,90000,100000,110000,150000],
   participationMonths := 60, serviceMonths := 60, ageMonths := 756,
   evidenceOfAggregationEquivalenceAndAdjustments := true}

def mission403 (spent : Nat) : AdditionInputs :=
  {employer := 10000, employee := 0, forfeitures := 0, compensationIncludingDeferred := 2000,
   terms := .church403 2000 spent true true 17000, exclusionsAndAggregationVerified := true}

def churchLimitYear (spent : Nat) : AggregatedPlanLimits :=
  {definedBenefit := none, annualAccount := some (mission403 spent)}

def highPayLimitYear : AggregatedPlanLimits :=
  {definedBenefit := some shortWorkingHistory, annualAccount := none}

def allAggregatedPlanLimits (x : AggregatedPlanLimits) : List Finding :=
  let pass := planLimitsPass x
  let db := x.definedBenefit
  let dc := x.annualAccount
  let applies := instructionIf true
  List.flatten [[instructionIf (pass == some false) "Limit blocks trust qualification." ++ instructionIf (pass == some true) "§415 limits satisfied for tested participant." ++ reviewIf pass.isNone "Verify aggregation and adjusted amounts.",
   optionalAmount (db.bind annualBenefitFailure),
   optionalAmount ((dc.bind measuredAnnualAdditions).map (·.excessContributions)),
   applies "Apply limits across specified retirement vehicles.",
   applies "§403(a) annuity plan.",
   applies "§403(b) annuity contract.",
   applies "§408(k) simplified pension.",
   instructionIf (pass == some false) "Excess defeats respective qualification."],
    whenPlanApplies db.isSome (definedBenefitLimitRows (db.getD shortWorkingHistory)),
    whenPlanApplies dc.isSome (additionLimitRows (dc.getD (mission403 0))),
    indexedAndCombinedLimits x]

theorem five_year_cap_uses_consecutive_pay :
    annuityMaximum415 shortWorkingHistory = some 60000 ∧
    annualBenefitFailure {shortWorkingHistory with straightLifeAnnual := 60001} = some 1 ∧
    proratingMonths shortWorkingHistory 3 = 12 := by decide +kernel

theorem only_church_excess_uses_lifetime_room :
    measuredAnnualAdditions (mission403 35000) = some ⟨2000,0,5000,0⟩ ∧
    planLimitsPass (churchLimitYear 33000) = some true ∧
    planLimitsPass (churchLimitYear 33001) = some false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
