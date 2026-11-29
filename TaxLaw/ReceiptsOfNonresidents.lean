import TaxLaw.ContinuingRegistration
import TaxLaw.Team
namespace TaxLaw.MembersLaw
open Lean
open Situs
open California (Date)
deriving instance Repr,ToJson,FromJson for Situs.Gross, Situs.Distribution

def sourceGross (g : Gross) := if g.nonresident then some (gross g) else none
theorem protected_amount (g : Gross) (v : Int) :
    sourceGross g = some v ↔ g.nonresident ∧
    (g.protection=.notProtected → v=g.fromCalifornia) ∧ (g.protection≠.notProtected → v=0) := by
  simp only [sourceGross,gross,beq_iff_eq]; grind

structure StockIncome where
  receipt : Int
  situs : Intangible
  security : Investment
  nonresidentWhenEarned : Bool
  deriving Repr,ToJson,FromJson
def investmentSitus (x : StockIncome) :=
  if valid x.security then
    some (inState x.situs, x.nonresidentWhenEarned && excluded x.security,
      share x.receipt (!x.nonresidentWhenEarned) x.situs x.security) else none

theorem override_business (x : StockIncome) (v : Bool × Bool × Int) :
    investmentSitus x = some v ↔ valid x.security ∧
      (v.1 ↔ x.situs.businessSitus ∨ (x.situs.localTradesOrBrokerOrders ∧
        x.situs.regularSystematicContinuousBusiness ∧ x.situs.profitOrGainFromThatActivity)) ∧
      (v.2.1 ↔ x.nonresidentWhenEarned ∧ eligible x.security ∧ ¬business x.security) ∧
      v.2.2 = (if ¬x.nonresidentWhenEarned ∨ v.1 ∧ ¬v.2.1 then x.receipt else 0) := by
  rw [←irrespective_of_situs]
  rcases v with ⟨b,c,m⟩
  simp only [investmentSitus,investor_priority,excluded]
  grind

def ratioTests (q : Ratios) := if consistent q then some (investmentEntity q) else none
theorem investment_pair (q : Ratios) (b : Bool) :
    ratioTests q = some b ↔ consistent q ∧
    (b ↔ 90*q.allAssetCost ≤ 100*eligibleCost q ∧ 90*q.grossIncome ≤ 100*q.interestDividendsAndQualifyingGains) := by
  rw [←two_tests]
  unfold ratioTests; grind

def receivedFromTrust (q : Distribution) :=
  if q.nonresidentBeneficiary && q.distributedOrDistributable then some (traced q) else none
theorem taxed_to_beneficiary (q : Distribution) (v : Int) :
    receivedFromTrust q = some v ↔ q.nonresidentBeneficiary ∧ q.distributedOrDistributable ∧
      (q.intangible = none → v = q.tracedCA) ∧
      (∀ amount site, q.intangible = some (amount,site) → v = if inState site then amount else 0) := by
  simp only [receivedFromTrust,traced,Bool.and_eq_true]
  cases q.intangible with
  | none => simp; grind
  | some p => rcases p with ⟨s,i⟩; simp; grind

structure Retired where
  day : Date
  nonresidentUponReceipt : Bool
  section114Effective : Bool
  plan : Plan
  amountOtherwiseSourced : Nat
  deriving Repr,ToJson,FromJson

def awayIncome (q : Retired) :=
  if q.day.valid then
    let exempt := canExclude ⟨q.nonresidentUponReceipt,q.day.stamp,q.section114Effective,q.plan⟩
    some (exempt,if exempt then 0 else q.amountOtherwiseSourced) else none

theorem paid_after_leaving (q : Retired) (v : Bool × Nat) :
    awayIncome q = some v ↔ q.day.valid ∧
    (v.1 ↔ q.nonresidentUponReceipt ∧ q.day.stamp ≥ 19960101 ∧ q.section114Effective ∧ qualified q.plan) ∧
    (v.1 → v.2=0) ∧ (¬v.1 → v.2=q.amountOtherwiseSourced) := by
  rcases v with ⟨t,d⟩; cases t <;> simp [awayIncome,canExclude] <;> grind

theorem benefits_pattern (b : Benefits) (v : Bool) :
    some (pattern b) = some v ↔
    (v ↔ (b.equalIgnoringPermittedAdjustments ∧ b.atLeastAnnual ∧
             (b.lifeOrJointLifeOrExpectancies ∨ 10 ≤ b.periodYears)) ∨
          (b.afterRelevantEmploymentEnds ∧ b.solelyExcessOverListedPlanLimits)) := by
  cases v <;> simp [pattern] <;> grind

def receiptRatio (n : Nat) : Ratios := ⟨85000,3000,2000,100000,n,50000⟩
def portfolio (n : Nat) (localMoney : Bool) : StockIncome :=
  ⟨20000,⟨true,false,false,false⟩,⟨.optionOn .stockOrConvertible,.partner (receiptRatio n),.long,false,localMoney⟩,true⟩
def installment (y : Nat) : Benefits := ⟨true,true,false,y,true,false⟩
def retiredPartner (y : Nat) : Retired :=
  ⟨⟨2025,2,20⟩,true,true,.partner7701a2 true true true true (installment y),8400⟩
end TaxLaw.MembersLaw
