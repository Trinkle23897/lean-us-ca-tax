import TaxLaw.HardshipFundingWaivers
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (FundType CompanyPlan Book)
open California (Date)
def normal430 (q : CompanyPlan) := (EmployeePlan.minimumRequired q,EmployeePlan.unpaid q)

def BeforeAndAfter (q : CompanyPlan) (v : Nat × Nat) :=
   (q.assetsNetOfRequiredBalances<q.target →
        v.1=q.normalCost+q.shortfallInstallment+q.waiverInstallment) ∧
   (q.assetsNetOfRequiredBalances≥q.target →
        v.1+min q.normalCost (q.assetsNetOfRequiredBalances-q.target)=q.normalCost) ∧
   v.2+min v.1 (q.eligibleOffsetElected+q.actualAtValuationDate) = v.1

theorem excess_reduces_normal (q : CompanyPlan) (v : Nat × Nat) :
    some (normal430 q)=some v ↔ BeforeAndAfter q v := by
  cases v; simp [normal430,BeforeAndAfter,EmployeePlan.minimumRequired,EmployeePlan.unpaid];grind

structure BeforePayment where
  minimumAfterWaiver : Nat
  precedingFundedPercentBP : Nat
  carryover : Nat
  prefunded : Nat
  elected : Nat
  deriving Repr, ToJson, FromJson

/-- §430(f)(3). Apply the funding standard carryover balance
    before the prefunding balance. Ordinary eligible elections. -/
def balances430 (p : BeforePayment) :=
  if (p.precedingFundedPercentBP<8000 && p.elected>0) ||
     p.elected>min p.minimumAfterWaiver (p.carryover+p.prefunded) then none
  else some (p.minimumAfterWaiver-p.elected,p.carryover-p.elected,p.prefunded-(p.elected-p.carryover))

theorem carry_before_prefunded (p : BeforePayment) (v : Nat × Nat × Nat) :
    balances430 p=some v ↔
       (p.precedingFundedPercentBP≥8000 ∨ p.elected=0) ∧
       v.1+p.elected=p.minimumAfterWaiver ∧
       v.2.1+v.2.2+p.elected=p.carryover+p.prefunded ∧
       v.2.1≤p.carryover ∧ v.2.2≤p.prefunded ∧ (v.2.1=0 ∨ v.2.2=p.prefunded) := by
  obtain ⟨a,b,c⟩:=v
  simp [balances430];omega

def BookDeficit (b : Book) (n : Nat) :=
  n + min b.charges b.credits = b.charges

def Standard412 : FundType → Nat → Prop
  | .company c,n => BeforeAndAfter c (EmployeePlan.minimumRequired c,n)
  | .purchase target made,n => min made target+n=target
  | .multi b,n | .csec b,n => BookDeficit b n

theorem contribution_or_account (q : FundType) (v : Nat) :
    some (EmployeePlan.currentShortfall q) = some v ↔ Standard412 q v := by
  cases q <;> simp [Standard412,BookDeficit,EmployeePlan.currentShortfall,
     EmployeePlan.deficit,←excess_reduces_normal,normal430] <;> omega

structure Restoration where
  ledger : Book
  receivedCertificate : Date
  wasInRestorationLastYear : Bool
  shortestPracticalRecoveryYears : Nat
  deriving Repr, ToJson, FromJson

inductive Duty433 where
  | noRestoration (shortfall : Nat)
  | adoptOrUpdate (shortfall : Nat) (update : Bool) (unadjustedDeadline : Date) (recoverInYears : Nat)
  deriving DecidableEq, Repr, ToJson

def restore (x : Restoration) : Option Duty433 :=
  let n := EmployeePlan.deficit x.ledger
  if !EmployeePlan.restoration x.ledger then some (.noRestoration n) else
  if x.receivedCertificate.valid2025 then some (.adoptOrUpdate n x.wasInRestorationLastYear
      (California.Statute.plusDays 180 x.receivedCertificate) (max 7 x.shortestPracticalRecoveryYears)) else none

def RestorationPeriod (x : Restoration) : Duty433 → Prop
 | .noRestoration n => BookDeficit x.ledger n ∧ x.ledger.fundingBP≥8000
 | .adoptOrUpdate n update deadline years =>
     BookDeficit x.ledger n ∧ x.ledger.fundingBP<8000 ∧ x.receivedCertificate.valid2025 ∧
     update=x.wasInRestorationLastYear ∧ deadline=California.Statute.plusDays 180 x.receivedCertificate ∧
     7 ≤ years ∧ x.shortestPracticalRecoveryYears ≤ years ∧ (years=7 ∨ years=x.shortestPracticalRecoveryYears)

theorem restore_to_full_funding (x : Restoration) (v : Duty433) :
    restore x = some v ↔ RestorationPeriod x v := by
  cases v <;> simp [restore,RestorationPeriod,EmployeePlan.restoration,EmployeePlan.deficit,BookDeficit] <;> grind

def restoreBasis (bp : Nat) : Restoration := ⟨⟨140000,90000,bp⟩,⟨2025,2,27⟩,true,5⟩
end TaxLaw.RetirementLaw
