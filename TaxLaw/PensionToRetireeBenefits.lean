import TaxLaw.SponsorCorporateReturns
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (Redirect Outflow)

/-- §420(b),(e)(7). "Exceeds" on both prior valuation dates
    and "not more than" on this transfer. Use the lesser of
    two net valuation bases in each year. -/
def LimitedAssetTest (p : Redirect) :=
  10000*p.requested ≤ 175*EmployeePlan.value p.thisYear ∧
  100*EmployeePlan.value p.previous.1 > 110*p.previous.1.targetAndNormalCost ∧
  100*EmployeePlan.value p.previous.2 > 110*p.previous.2.targetAndNormalCost

theorem previous_two_years (x : Redirect) :
    EmployeePlan.limitedTransfer x ↔ LimitedAssetTest x := by
  simp [EmployeePlan.limitedTransfer,EmployeePlan.wellFunded,LimitedAssetTest];omega

def SingleTransfer (x : Redirect) :=
   x.requested>0 ∧ x.onlyTransferToPlanAccountLawfulVestedUseRules ∧
   x.requested≤x.reasonableRetireeEstimate ∧
   x.guaranteedAnnualCost ≥ x.highestOverlappingRequired ∧
   x.guaranteedAnnualCost ≥ max x.applicableEmployerCostPrior.1 x.applicableEmployerCostPrior.2 ∧
   ((LimitedAssetTest x ∧ 7≤x.yearsGuaranteed ∧
      100*x.requested+110*x.thisYear.targetAndNormalCost ≤ 100*EmployeePlan.value x.thisYear) ∨
    (¬LimitedAssetTest x ∧ 5≤x.yearsGuaranteed ∧
      100*x.requested+125*x.thisYear.targetAndNormalCost ≤ 100*EmployeePlan.value x.thisYear))

theorem actual_amount_and_cost_floor (p : Redirect) :
    EmployeePlan.canRedirect p ↔ SingleTransfer p := by
  have amt : EmployeePlan.limitedTransfer p → p.requested ≤ 7*EmployeePlan.value p.thisYear/400 := by
    simp [EmployeePlan.limitedTransfer];omega
  cases h:EmployeePlan.limitedTransfer p <;>
    simp [EmployeePlan.canRedirect,SingleTransfer,EmployeePlan.ceilingTransfer,
      EmployeePlan.maintainedFor,EmployeePlan.costFloor,←previous_two_years,Retirement.centsUp,h] at * <;> grind

/-- Current plan year transfers without §420(f) adjustments. -/
def eligibleTransfer (p : Redirect) := (EmployeePlan.releaseFunds p).toOption

def ReturnedToPension (p : Redirect) (v : Outflow) :=
   p.usual420NoFutureTransfersOrSpecialRules ∧ p.usedForEligibleLiabilities≤p.requested+p.attributableIncome ∧
   (v.lowerAssetTest ↔ LimitedAssetTest p) ∧ v.thresholdForRequestedAmount=EmployeePlan.ceilingTransfer p ∧
   v.maintenanceYears=(if v.lowerAssetTest then 7 else 5) ∧ v.costProtected=EmployeePlan.costFloor p ∧
   (v.qualifies ↔ SingleTransfer p) ∧
    if v.qualifies then
       ∃ n, p.usedForEligibleLiabilities+n=p.requested+p.attributableIncome ∧
            v.mustRetransfer=some n ∧ v.employerExciseCents=some (20*n)
    else v.mustRetransfer=none ∧ v.employerExciseCents=none

theorem unused_is_reversion (q : Redirect) (v : Outflow) :
    eligibleTransfer q=some v ↔ ReturnedToPension q v := by
  simp only [eligibleTransfer,EmployeePlan.releaseFunds]
  split
  · change none=some v ↔ _
    simp_all [ReturnedToPension];grind
  · rename_i ok
    have used : q.usedForEligibleLiabilities ≤ q.requested+q.attributableIncome := by
      simp at ok; grind
    have n (a : Nat) : q.usedForEligibleLiabilities+a=q.requested+q.attributableIncome ↔
                         a=EmployeePlan.repayToPlan q := by unfold EmployeePlan.repayToPlan;omega
    change some (Outflow.mk (EmployeePlan.limitedTransfer q) (EmployeePlan.ceilingTransfer q)
       (EmployeePlan.maintainedFor q) (EmployeePlan.costFloor q) (EmployeePlan.canRedirect q)
       (if EmployeePlan.canRedirect q then some _ else none)
       (if EmployeePlan.canRedirect q then some _ else none))=some v ↔ _
    cases v
    simp [ReturnedToPension,n,←previous_two_years,←actual_amount_and_cost_floor,
          EmployeePlan.maintainedFor,used] at *;grind
end TaxLaw.RetirementLaw
