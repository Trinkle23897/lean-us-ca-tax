import TaxLaw.DeductionOrder
import TaxLaw.ResearchCosts

namespace TaxLaw.Expense
open SourceReading

def net : Article "CA:24341" := ⟨direct (fun _ : Int × Nat × Nat => true)
  (fun x => x.1-x.2.1-x.2.2)⟩

/-- §162(r). Dollars of premium disallowed. The endpoints are exact. -/
def fdic (groupClosingAssets premium : Nat) :=
  if groupClosingAssets ≤ 10000000000 then 0
  else if groupClosingAssets ≥ 50000000000 then premium
  else min premium (((groupClosingAssets-10000000000)*premium+20000000000)/40000000000)

theorem endpoints (a fee : Nat) :
    (a ≤ 10000000000 → fdic a fee = 0) ∧ (a ≥ 50000000000 → fdic a fee = fee) := by
  unfold fdic; split <;> simp_all <;> omega

def insurance := direct (fun _ : Nat × Nat => true)
  (fun x => (fdic x.1 x.2,false)) -- no Article 9 franchise rule
def personalBank : Article "CA:17201.2" := ⟨insurance⟩
def companyBank : Article "CA:24343.1" := ⟨insurance⟩

structure Contract where
  writtenBindingFrom : Option Nat
  materiallyChangedSinceCutoff : Bool
  otherwiseCovered162m2025 : Bool
  deductibleSubjectToCeilingUnderOldLaw : Nat
  compensation : Nat

def protectedContract (state : Bool) (x : Contract) := !x.materiallyChangedSinceCutoff &&
  x.writtenBindingFrom.any (· ≤ if state then 20190331 else 20171102)

def disallowedPay (state : Bool) (x : Contract) :=
  let included := if protectedContract state x then min x.compensation x.deductibleSubjectToCeilingUnderOldLaw
    else if x.otherwiseCovered162m2025 then x.compensation else 0
  included-1000000

def publicPay : Article "CA:17271" :=
  ⟨direct (fun _ => true) (disallowedPay true)⟩

inductive BusinessItem where
  | salary (actualServices : Bool) (reasonableCeiling paid : Nat)
  | travel (awayFromHome temporaryWithinYear nonLavish : Bool) (amount : Nat)
  | rent (requiredContinuedUse noTitleOrEquity : Bool) (amount : Nat)
  | bank (assets premium : Nat)
  | chief (pay : Contract)
  | other (amount : Nat)

structure Current where
  ordinaryNecessaryWhileCarryingOnTradeThisYear : Bool
  item : BusinessItem
  mustCapitalize : Bool
  barredPoliticalLobbyingIllegalKickbackOrNDA : Bool
  paidToOrAtDirectionOfGovernmentForViolationOrInvestigation : Bool
  identifiedAsRestitutionRemediationCompliance : Bool
  establishedRestitutionRemediationCompliance : Bool
  investigationCosts : Bool

def penalty (x : Current) :=
  x.paidToOrAtDirectionOfGovernmentForViolationOrInvestigation &&
    !(x.identifiedAsRestitutionRemediationCompliance &&
      x.establishedRestitutionRemediationCompliance && !x.investigationCosts)

def beforeFurtherLimits (s : Bool) (x : Current) :=
  if !x.ordinaryNecessaryWhileCarryingOnTradeThisYear || x.mustCapitalize ||
      x.barredPoliticalLobbyingIllegalKickbackOrNDA || penalty x then 0
  else match x.item with
    | .salary services cap paid => if services then min cap paid else 0
    | .travel away temporary reasonable n => if away && temporary && reasonable then n else 0
    | .rent required equity n => if required && equity then n else 0
    | .bank a p => p-fdic a p
    | .chief c => c.compensation-disallowedPay s c
    | .other n => n

theorem identification_alone (x : Current) (s : Bool)
    (g : x.paidToOrAtDirectionOfGovernmentForViolationOrInvestigation = true)
    (e : x.establishedRestitutionRemediationCompliance = false) :
    beforeFurtherLimits s x = 0 := by simp [beforeFurtherLimits,penalty,g,e]

def trade : Article "US:162" :=
  ⟨direct Current.ordinaryNecessaryWhileCarryingOnTradeThisYear (beforeFurtherLimits false)⟩
def stateTrade : Article "CA:24343" :=
  ⟨direct Current.ordinaryNecessaryWhileCarryingOnTradeThisYear (beforeFurtherLimits true)⟩

structure Club where
  clubDivision9OtherThan23425 : Bool
  limitsMembershipOrServiceForAncestryOrNonGenetic11135 : Bool
  coveredAlcoholLicense : Bool
  otherwiseDeductible162 : Nat

def discriminatory := direct (fun x : Club =>
  x.clubDivision9OtherThan23425 && x.limitsMembershipOrServiceForAncestryOrNonGenetic11135)
  (fun x => (x.otherwiseDeductible162,x.coveredAlcoholLicense))
def club : Article "CA:17269" := ⟨discriminatory⟩
def clubCorp : Article "CA:24343.2" := ⟨discriminatory⟩

def unlawful : Article "CA:17286" := ⟨direct
  (fun x : Bool × Nat => x.1) (fun x => ("ifUSLawAppliedToPaymentAndOfficialDeny",x.2))⟩

structure LateReport where
  required13050Or18631 : Bool
  filed : Option Nat
  extendedDue : Nat
  asOf : Nat
  pay : Nat

def reportLate (x : LateReport) :=
  x.required13050Or18631 && x.asOf > x.extendedDue &&
    !x.filed.any (· ≤ x.extendedDue)
def unreported : Article "CA:17299.8" :=
  ⟨direct reportLate (fun x => ("FTBMayDisallow",x.pay))⟩

inductive Commute where
  | parkingCashOut65088 | parkingEquivalent
  | poolSubsidy | employeeOrDependentPass (schoolK12 : Bool)
  | facilityImprovement (monthsSinceService : Nat)
  | service (eligibleNoncapitalCost : Bool)
  | other

def serviceExpense (c : Commute) (cost : Nat) :=
  match c with
  | .service false | .other | .employeeOrDependentPass true => 0
  | .facilityImprovement n => Research.recognized cost 36 n
  | _ => cost

def commuter : Article "CA:24343.5" := ⟨direct (fun _ : Commute × Nat => true)
  (fun x => serviceExpense x.1 x.2)⟩
def cashOut : Article "CA:17202" := ⟨direct
  (fun x : Commute × Nat => match x.1 with | .parkingCashOut65088 => true | _ => false)
  (fun x => x.2)⟩

structure Coverage where
  earnedFromSupportingTrade : Nat
  monthlyPaymentsAfterOtherCapsWithSubsidizedPlanEligibility : List (Nat × Bool)

def health (x : Coverage) :=
  min x.earnedFromSupportingTrade
    (x.monthlyPaymentsAfterOtherCapsWithSubsidizedPlanEligibility.map
      (fun (premium,available) => if available then 0 else premium)).sum
def healthPlan : Article "CA:17273" := ⟨direct (fun x : Coverage =>
  x.monthlyPaymentsAfterOtherCapsWithSubsidizedPlanEligibility.length == 12) health⟩

structure Doctor where
  licensedParticipatingPhysicianOrSurgeonAndEligibleTrust : Bool
  paid : Nat
  unusedIndependentComparablePremium : Nat
  paymentYear : Nat
  asOfYear : Nat
  refundNow : Nat
  previouslyDeductedFromRefundedAmount : Nat

def coverage (x : Doctor) :=
  let limit := x.paymentYear+5
  let allowed := if x.asOfYear ≤ limit then min x.paid x.unusedIndependentComparablePremium else 0
  (allowed,if x.asOfYear < limit then x.paid-allowed else 0,
    min x.refundNow x.previouslyDeductedFromRefundedAmount,decide (x.refundNow > 0))

def malpractice : Article "CA:17278" := ⟨direct (fun x : Doctor =>
  x.licensedParticipatingPhysicianOrSurgeonAndEligibleTrust && x.paymentYear ≤ x.asOfYear) coverage⟩

def mutualSavings : Article "CA:24370" := ⟨direct (fun _ : Nat × Nat × Nat => true)
  (fun m => m.1+min m.2.1 m.2.2)⟩ -- nonowners, owner interest, certified prior-rate equivalent

end TaxLaw.Expense
