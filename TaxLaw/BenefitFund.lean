import TaxLaw.ESOPTransfers

namespace TaxLaw.EmployeePlan
open Lean SourceReading
open California (Date)

-- §417(a),(b),(g). Consent covers only the spouse to whom it relates.
structure Survivor where
  lifetimeActuarialEquivalence : Bool
  survivorBP : Nat
  electedDate : Date
  annuityStarts : Date
  requiredExplanationAndElectionUnrevoked : Bool
  sameSpouse : Bool
  consentWrittenWitnessedAcknowledged : Bool
  beneficiaryLockedOrSpouseExpresslyAllowsChange : Bool
  representativeSatisfiedConsentUnobtainable : Bool
  deriving Repr, ToJson, FromJson
def survivorForm (q : Survivor) :=
  q.lifetimeActuarialEquivalence && 5000 ≤ q.survivorBP && q.survivorBP ≤ 10000
def alternativeBP (q : Survivor) := if q.survivorBP < 7500 then 7500 else 5000
def consent (q : Survivor) :=
  q.sameSpouse && (q.representativeSatisfiedConsentUnobtainable ||
   (q.consentWrittenWitnessedAcknowledged && q.beneficiaryLockedOrSpouseExpresslyAllowsChange))
def forego (q : Survivor) :=
  q.requiredExplanationAndElectionUnrevoked && consent q && q.electedDate.stamp ≤ q.annuityStarts.stamp &&
     q.annuityStarts.stamp ≤ (California.Statute.plusDays 179 q.electedDate).stamp
def survivorProtection : Article "US:417" :=
  ⟨direct survivorForm (fun q => (alternativeBP q,forego q))⟩
theorem spouse_specific (q : Survivor) (h : q.sameSpouse = false) :
    forego q = false := by simp [forego,consent,h]

-- §419A(f)(6) only when there is no employer-specific experience rating.
def excludedPool (employers peakShareBP : Nat) (experienceRated : Bool) :=
  employers > 1 && peakShareBP ≤ 1000 && !experienceRated
def safeCents (priorShortDisability priorMedical annualSUB1 annualSUB2 otherLimit : Nat) :=
  (175*priorShortDisability+350*priorMedical+375*(annualSUB1+annualSUB2)+1000*otherLimit)/1000

structure Fund where
  employerCount : Nat
  largestNormalContributionBP : Nat
  experienceRating : Bool
  directCostCents : Nat
  actuariallyNecessaryLimitCents : Nat
  certified : Bool
  sumOfSafeLimitsCents : Nat
  valueBeforeAdditionCents : Nat
  additionCents : Nat
  afterTaxIncomeCents : Nat
  paidPlusCarryCents : Nat
  keyAccountRequiredNotUsed : Bool
  discriminatory505b : Bool
  collectiveGoodFaithFinding : Bool
  fromExistingReserve512 : Bool
  postretireeMedicalOrLifeCents : Nat
  employerReversionCents : Nat
  neverAllowedForReversionCents : Nat
  verifiedEarningsNetUndeductedReturnRemovedAndItemsDisjoint : Bool
  deriving Repr, ToJson, FromJson
def costBasis (x : Fund) :=
  if x.certified then x.actuariallyNecessaryLimitCents
  else min x.sumOfSafeLimitsCents x.actuariallyNecessaryLimitCents
def allowedAddition (x : Fund) := min x.additionCents (costBasis x-x.valueBeforeAdditionCents)
def maxCost (x : Fund) := x.directCostCents+allowedAddition x-x.afterTaxIncomeCents
def employerDeduction (x : Fund) := min x.paidPlusCarryCents (maxCost x)
def employerTax (x : Fund) :=
  let bad := !x.fromExistingReserve512 &&
    (x.keyAccountRequiredNotUsed || (x.discriminatory505b && !x.collectiveGoodFaithFinding))
  (if bad then x.postretireeMedicalOrLifeCents else 0)+(x.employerReversionCents-x.neverAllowedForReversionCents)
def within (x : Fund) := !excludedPool x.employerCount x.largestNormalContributionBP x.experienceRating

def welfareCost : Article "US:419" := ⟨direct within employerDeduction⟩
def welfareCap : Article "US:419A" := ⟨direct within allowedAddition⟩
def diverted : Article "US:4976" := ⟨direct (fun _ => true) employerTax⟩

theorem needed_and_cash (x : Fund) :
    employerDeduction x ≤ maxCost x ∧ employerDeduction x ≤ x.paidPlusCarryCents ∧
    allowedAddition x ≤ x.actuariallyNecessaryLimitCents := by
  unfold employerDeduction allowedAddition costBasis; split <;> omega
theorem charged_once (x : Fund) (h : x.keyAccountRequiredNotUsed) (v : x.fromExistingReserve512 = false) :
    employerTax x = x.postretireeMedicalOrLifeCents+(x.employerReversionCents-x.neverAllowedForReversionCents) := by
  simp [employerTax,h,v]

structure WelfareEffect where
  assetLimitCents : Nat
  allowableAdditionCents : Nat
  qualifiedCostCents : Nat
  deductionCents : Nat
  nextYearCents : Nat
  employerExciseCents : Nat
  deriving Repr, DecidableEq, ToJson
def settleFund (q : Fund) : Except String WelfareEffect := do
  if !within q || q.employerCount == 0 || q.largestNormalContributionBP > 10000 ||
    q.neverAllowedForReversionCents > q.employerReversionCents ||
    !q.verifiedEarningsNetUndeductedReturnRemovedAndItemsDisjoint then
    throw "Confirm §419 scope, account benefits, reserve limits, after-tax income and net contributions. Excluded plans need separate deduction review."
  return ⟨costBasis q,allowedAddition q,maxCost q,employerDeduction q,
    q.paidPlusCarryCents-employerDeduction q,employerTax q⟩
def funded (certified old : Bool) : Fund :=
  ⟨1,10000,false,10000000,4500000,certified,safeCents 2000000 7000000 0 0 0,
   1800000,3000000,170000,14000000,true,true,true,old,1000000,500000,200000,true⟩

-- §4977. Totals after §414(b),(c),(m) aggregation, US employment
-- unless a regulation provides otherwise. h is the continuous 1984
-- employee-discount entitlement in an existing line of business.
def fringe (elected sameLineException132h h existed1984 : Bool) (pay exemptValue : Nat) :=
  (elected && !sameLineException132h && h && existed1984,
   if elected then ((100*exemptValue-pay)*3+5)/10 else 0)
def excessFringe : Article "US:4977" :=
  ⟨direct (fun t : Bool × Bool × Bool × Bool × Nat × Nat => t.1)
     (fun t => fringe t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)⟩

theorem one_percent_fringe (p v : Nat) (h : 100*v ≤ p) (op except hist old : Bool) :
    (fringe op except hist old p v).2 = 0 := by
  simp [fringe,Nat.sub_eq_zero_of_le h]
end TaxLaw.EmployeePlan
