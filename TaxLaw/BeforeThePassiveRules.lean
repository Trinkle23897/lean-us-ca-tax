import TaxLaw.FarmMembership
namespace TaxLaw.CarryLaw
open Lean
/-- §461(j) stands separately from §461(l). Historical owner
    statements include only their share of processing, including
    qualifying subchapter T, and prorated payments. Enter prior
    deferred loss in the year first allowed. -/
structure FarmYears where
 claimYear : Nat
 noncorporateOwner : Bool
 directCountercyclicalOrSubstitutePayment : Bool
 commodityCreditCorporationLoan : Bool
 farmer263A : Bool
 incomeBeforeProcessing : Nat
 processingAndCooperativeShare : Int
 deductionsIncludingEarlierDeferredLoss : Nat
 casualtyDiseaseAndDroughtDeductions : Nat
 separate : Bool
 netPriorAfterDeferralsEarliestFirst : List Int
 sameStatusOrAdjustmentsResolved : Bool
 deriving ToJson,FromJson,Repr
def farmOnly (ca : Bool) (x : FarmYears) :=
 !ca && 2010≤x.claimYear && x.claimYear<2018 && x.noncorporateOwner &&
 x.farmer263A && (x.directCountercyclicalOrSubstitutePayment || x.commodityCreditCorporationLoan)
def nextFarm (ca : Bool) (x : FarmYears) : Option Nat :=
 if !farmOnly ca x then some 0 else
 if !x.sameStatusOrAdjustmentsResolved || x.netPriorAfterDeferralsEarliestFirst.length != 5 ||
   x.casualtyDiseaseAndDroughtDeductions>x.deductionsIncludingEarlierDeferredLoss then none else
 let floor:=max (if x.separate then 150000 else 300000) x.netPriorAfterDeferralsEarliestFirst.sum
 some ((x.deductionsIncludingEarlierDeferredLoss:Int)-x.casualtyDiseaseAndDroughtDeductions-
       x.incomeBeforeProcessing-x.processingAndCooperativeShare-floor).toNat
def Subsidized (ca : Bool) (x : FarmYears) :=
 ¬ca ∧ 2010≤x.claimYear ∧ x.claimYear≤2017 ∧ x.noncorporateOwner ∧
 x.farmer263A ∧ (x.directCountercyclicalOrSubstitutePayment ∨ x.commodityCreditCorporationLoan)
theorem before_passive (ca : Bool) (x : FarmYears) (n : Nat) :
 nextFarm ca x=some n ↔
 (¬Subsidized ca x ∧ n=0) ∨
 (Subsidized ca x ∧ x.sameStatusOrAdjustmentsResolved ∧ x.netPriorAfterDeferralsEarliestFirst.length=5 ∧
  x.casualtyDiseaseAndDroughtDeductions≤x.deductionsIncludingEarlierDeferredLoss ∧
  (n:Int)=max 0 ((x.deductionsIncludingEarlierDeferredLoss:Int)-
    x.incomeBeforeProcessing-x.processingAndCooperativeShare-x.casualtyDiseaseAndDroughtDeductions-
    max x.netPriorAfterDeferralsEarliestFirst.sum (if x.separate then 150000 else 300000))) := by
 have test:farmOnly ca x ↔ Subsidized ca x:=by simp [farmOnly,Subsidized,and_assoc];grind
 unfold nextFarm
 rw [←test]
 cases farmOnly ca x <;>simp <;>grind
def pastFarm (y : Nat) : FarmYears :=
 ⟨y,true,true,false,true,200000,28000,760000,40000,false,[100000,130000,-38000,78000,88000],true⟩
-- Reporting discretion (§461(j)(6)), mandatory reporting rules
-- as deemed necessary (§461(l)(5)), special authority to issue
-- rules for changes of status and other pass-throughs.
inductive FarmReporting where
 | fiveYearStatusChanges | otherFlowthrough | additionalFarmReports | additionalBusinessReports
 deriving Repr,ToJson,FromJson,DecidableEq
inductive Authority where
 | shall | shallWhenNecessary | mayAsNecessary | mayAsAppropriate
 deriving Repr,DecidableEq,ToJson
def regulations : FarmReporting → Authority
 | .fiveYearStatusChanges=>.shall
 | .otherFlowthrough=>.mayAsNecessary
 | .additionalFarmReports=>.mayAsAppropriate
 | .additionalBusinessReports=>.shallWhenNecessary
theorem other_flowthrough (x : FarmReporting) (v : Authority) :
 some (regulations x)=some v ↔
 (x=.fiveYearStatusChanges ∧ v=.shall) ∨
 (x=.otherFlowthrough ∧ v=.mayAsNecessary) ∨
 (x=.additionalFarmReports ∧ v=.mayAsAppropriate) ∨
 (x=.additionalBusinessReports ∧ v=.shallWhenNecessary) := by
 cases x <;>simp [regulations,eq_comm]

end TaxLaw.CarryLaw
