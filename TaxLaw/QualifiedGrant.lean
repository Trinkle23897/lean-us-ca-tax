import TaxLaw.RestrictedPrice
namespace TaxLaw.ReceiptsLaw
open Lean
-- §83(i), IRS Notice 2018-97. Membership throughout the single
-- employer group (§414(b)), including part-year US or possession
-- service. Exclude §4980E(d)(4) and statutory excluded employees
-- before counting people, once per person per kind per grant year.
structure Employer where
  year : Nat
  predecessorOrIssuerPublicInEarlierYear : Bool
  writtenPlan : Bool
  countEmployees : Nat
  countOptionGrants : Nat
  countRSUGrants : Nat
  uniform423b5 : Bool
  differentOnlyInNonminimalShareCount : Bool
  testRSU : Bool
  deriving Repr,ToJson,FromJson
def groupEligible (e : Employer) : Option Bool :=
 let count := if e.testRSU then e.countRSUGrants else e.countOptionGrants
 if e.countEmployees=0 || max e.countOptionGrants e.countRSUGrants > e.countEmployees then none
 else some (!e.predecessorOrIssuerPublicInEarlierYear && e.writtenPlan &&
   5*count ≥ 4*e.countEmployees &&
   (e.year<2018 || e.uniform423b5 || e.differentOnlyInNonminimalShareCount))
def Grants (e : Employer) (k : Bool) : Prop :=
  0<e.countEmployees ∧ e.countOptionGrants≤e.countEmployees ∧ e.countRSUGrants≤e.countEmployees ∧
  (k = true ↔ e.writtenPlan ∧ ¬e.predecessorOrIssuerPublicInEarlierYear ∧
   (e.year≥2018 → e.uniform423b5 ∨ e.differentOnlyInNonminimalShareCount) ∧
   (if e.testRSU then 100*e.countRSUGrants≥80*e.countEmployees else 100*e.countOptionGrants≥80*e.countEmployees))
theorem never_pool_kinds (e : Employer) (k : Bool) : groupEligible e = some k ↔ Grants e k := by
 cases h : e.testRSU <;> simp [groupEligible,Grants,h] <;> grind

structure Worker where
  calendarYearsSinceOwner416 : Option Nat
  taxYearsSinceTopFourSEC : Option Nat
  everCEOorCFOorActing : Bool
  family318a1OfSuch : Bool
  agreesToWithholdingConditions : Bool
  deriving Repr,ToJson,FromJson
def barred83 (w : Worker) :=
 w.everCEOorCFOorActing || w.family318a1OfSuch || w.calendarYearsSinceOwner416.getD 11 ≤ 10 ||
   w.taxYearsSinceTopFourSEC.getD 11 ≤ 10
def employeeStatus (w : Worker) := (barred83 w,!barred83 w && w.agreesToWithholdingConditions)
theorem excluded_and_qualified (w : Worker) (v : Bool × Bool) :
 some (employeeStatus w) = some v ↔
 (v.1 = false ↔ ¬w.everCEOorCFOorActing ∧ ¬w.family318a1OfSuch ∧
     w.calendarYearsSinceOwner416.getD 11 > 10 ∧ w.taxYearsSinceTopFourSEC.getD 11 > 10) ∧
 (v.2 = true ↔ w.agreesToWithholdingConditions ∧ ¬v.1) := by
 cases v;simp [employeeStatus,barred83];grind

-- Repurchases for the calendar year before vesting. Subtract
-- deferral stock of a seller left with an earlier election. Second
-- output is the dollar total the corporation must report with
-- prescribed information for the year containing that year's end.
structure Buyback where
 outstandingAtStart : Bool
 purchaseDollars : Nat
 stockWithElection : Nat
 retainedEarlier : Nat
 reasonableSelection : Bool
 exhaustedOutstandingDeferralStock : Bool
 deriving Repr,ToJson,FromJson
def repurchases (b : Buyback) : Option (Bool × Option Nat) :=
 if b.retainedEarlier > b.stockWithElection || b.stockWithElection > b.purchaseDollars then none
 else some (b.purchaseDollars==0 || b.exhaustedOutstandingDeferralStock ||
      (b.reasonableSelection && 4*(b.stockWithElection-b.retainedEarlier) ≥ b.purchaseDollars),
   if b.outstandingAtStart && b.purchaseDollars>0 then some b.purchaseDollars else none)
def Repurchased (b : Buyback) (v : Bool × Option Nat) : Prop :=
 b.retainedEarlier≤b.stockWithElection ∧ b.stockWithElection≤b.purchaseDollars ∧
 (v.1 = true ↔ b.purchaseDollars=0 ∨ b.exhaustedOutstandingDeferralStock ∨
    b.reasonableSelection ∧ b.purchaseDollars+4*b.retainedEarlier ≤ 4*b.stockWithElection) ∧
 (if b.purchaseDollars=0 ∨ ¬b.outstandingAtStart then v.2=none else v.2=some b.purchaseDollars)
theorem quarter_or_all (b : Buyback) (v : Bool × Option Nat) :
 repurchases b = some v ↔ Repurchased b v := by
 cases v;simp [repurchases,Repurchased];grind
def startup (eligible : Nat) : Employer := ⟨2023,false,true,100,65,eligible,true,false,true⟩
def waged (years : Nat) : Worker := ⟨some years,none,false,false,true⟩
def purchase (earlier : Nat) : Buyback := ⟨true,40000,10000,earlier,true,false⟩
end TaxLaw.ReceiptsLaw
