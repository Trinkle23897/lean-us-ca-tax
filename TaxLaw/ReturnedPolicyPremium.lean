import TaxLaw.LegacyPolicy
namespace TaxLaw.ProtectedLaw
open Lean
-- Integer ages only. Chosen mortality tables and the
-- actuarial premium itself must be verified independently.
structure Projection where
  ageAtIssue : Nat
  latestMaturityAgePermitted : Nat
  initialBenefitOverCash : Nat
  currentBenefitOverCash : Nat
  lowestBenefitWithoutRiders : Nat
  endowment : Nat
  newBenefitNotReflected : Bool
  netSinglePremiumCalculation : Bool
  deriving Repr,ToJson,FromJson
def calculations (p : Projection) :=
 let last:=if p.netSinglePremiumCalculation then 95 else min 95 (p.ageAtIssue+20)
 (max last p.latestMaturityAgePermitted,min p.initialBenefitOverCash p.currentBenefitOverCash,
  min p.endowment p.lowestBenefitWithoutRiders,p.newBenefitNotReflected)
theorem limits_on_actuarial_inputs (x : Projection) (v : Nat × Nat × Nat × Bool) :
 some (calculations x)=some v ↔
 (if x.netSinglePremiumCalculation ∨ x.ageAtIssue≥75 then v.1=max 95 x.latestMaturityAgePermitted
    else v.1=max (20+x.ageAtIssue) x.latestMaturityAgePermitted) ∧
 v.2.1=min x.currentBenefitOverCash x.initialBenefitOverCash ∧
 v.2.2.1=min x.lowestBenefitWithoutRiders x.endowment ∧ v.2.2.2=x.newBenefitNotReflected := by
 rcases v with ⟨a,b,c,d⟩;simp [calculations];grind

structure PremiumCorrections where
 grossPaidSoFar : Nat
 reductionsNonIncome72e : Nat
 currentYearPremium : Nat
 refundPrincipal : Nat
 returnedToComplyWithInterest : Bool
 daysAfterEndYear : Nat
 associatedInterest : Nat
 nextPremium : Nat
 maximumToPreventLapseWithoutValueByYearEnd : Nat
 limit : Nat
 deriving Repr,ToJson,FromJson
def timely (x : PremiumCorrections) := x.returnedToComplyWithInterest && x.daysAfterEndYear≤60
def interim (x : PremiumCorrections) :=
 (x.grossPaidSoFar-x.reductionsNonIncome72e)-(if timely x then x.refundPrincipal else 0)
def remainingPremium (x : PremiumCorrections) :=
 if x.currentYearPremium>x.grossPaidSoFar || x.refundPrincipal>x.currentYearPremium ||
    x.reductionsNonIncome72e+x.refundPrincipal>x.grossPaidSoFar then none else
 let excess:=interim x+x.nextPremium
 let total:=if excess>x.limit && x.nextPremium≤x.maximumToPreventLapseWithoutValueByYearEnd
            then interim x else excess
 some (interim x,total,if timely x then some x.associatedInterest else none)
theorem sixty_days_and_lapse (x : PremiumCorrections) (v : Nat × Nat × Option Nat) :
 remainingPremium x=some v ↔
 x.currentYearPremium≤x.grossPaidSoFar ∧ x.refundPrincipal≤x.currentYearPremium ∧
 x.reductionsNonIncome72e+x.refundPrincipal≤x.grossPaidSoFar ∧
 (if x.daysAfterEndYear≤60 ∧ x.returnedToComplyWithInterest then
  v.1+x.reductionsNonIncome72e+x.refundPrincipal=x.grossPaidSoFar ∧ v.2.2=some x.associatedInterest
 else v.1+x.reductionsNonIncome72e=x.grossPaidSoFar ∧ v.2.2=none) ∧
 (if v.1+x.nextPremium≤x.limit ∨ x.nextPremium>x.maximumToPreventLapseWithoutValueByYearEnd
   then v.2.1=v.1+x.nextPremium else v.2.1=v.1) := by
 rcases v with ⟨a,b,c⟩;simp [remainingPremium,interim,timely];grind
def onReturn (d : Nat) : PremiumCorrections :=
 ⟨13000,700,1300,300,true,d,60,110,110,12000⟩
end TaxLaw.ProtectedLaw
