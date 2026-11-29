import TaxLaw.InterestRules
import TaxLaw.DividendHolding

namespace TaxLaw.Overhead
open Lean SourceReading

inductive Exception where
  | none | mining | research | conservation | fertilizer | accessibility
  | tertiary | expensing179 | oldEnergy179BE | special24356_7

def excepted (state : Bool) : Exception → Bool
  | .none => false
  | .tertiary | .expensing179 | .oldEnergy179BE => !state
  | .special24356_7 => state
  | _ => true

structure CapitalOutlay where
  newBuildingOrPermanentImprovement : Bool
  separatelyAuthorized : Exception
  restoringExhaustionAlreadyRecovered : Bool
  amount : Nat

/-- Scope is the bar on expensing under §263(a) or §24422
    itself, before specific overriding rules are applied. -/
def capitalOutlay (s : Bool) := direct (fun x : CapitalOutlay =>
  x.restoringExhaustionAlreadyRecovered ||
   (x.newBuildingOrPermanentImprovement && !excepted s x.separatelyAuthorized))
  CapitalOutlay.amount
def cap : Article "US:263" := ⟨capitalOutlay false⟩
def capCA : Article "CA:24422" := ⟨capitalOutlay true⟩

def election := direct (fun p : Bool × Bool × Nat =>
  p.1 && p.2.1) (fun p => (0,p.2.2)) -- regulations permit, taxpayer elected, annual charges
def addToBasis : Article "US:266" := ⟨election⟩
def addCA : Article "CA:24426" := ⟨election⟩

structure Site where
  ownerOrLesseeOfStructureDemolished : Bool
  netLoss : Nat
  demolitionCosts : Nat
  previouslyExpensedUnderExpressStatutoryException : Nat
  landBasis : Nat

def siteCosts (x : Site) := x.netLoss+x.demolitionCosts-x.previouslyExpensedUnderExpressStatutoryException
def newSite (x : Site) := (siteCosts x,x.landBasis+siteCosts x)
def demolition : Article "US:280B" := ⟨direct Site.ownerOrLesseeOfStructureDemolished newSite⟩
def demoCA : Article "CA:24442" := ⟨demolition.rule⟩

def field : Article "US:268" :=
  ⟨direct (fun standingCrop1231 : Bool × Nat => standingCrop1231.1)
    (fun p => ("denyProductionDeductionsIncludingOtherYears",p.2))⟩

structure Minerals where
  coalOrIron631AndContractIncomeThisYear : Bool
  makingAdministrationAndPreservation : Nat
  depletionBasisDisposed : Nat
  realized : Nat
  alreadyReduced1231 : Nat

def loss165 (c : Minerals) := c.makingAdministrationAndPreservation +
  c.depletionBasisDisposed-c.realized-c.alreadyReduced1231
def mineral : Article "US:272" := ⟨direct Minerals.coalOrIron631AndContractIncomeThisYear
  (fun x => (x.makingAdministrationAndPreservation,loss165 x))⟩

theorem deduction_not_expensed (c : Minerals)
    (p : c.makingAdministrationAndPreservation+c.depletionBasisDisposed ≤ c.realized+c.alreadyReduced1231) :
    loss165 c = 0 := by unfold loss165; omega

structure Production where
  producedRealOrTangiblePersonal : Bool
  acquiredInventoryPropertyForResale : Bool
  shelter : Bool
  prior : List Interest.Receipts
  specialStatutoryExceptionApplies : Bool
  directCost : Nat
  allocableIndirectNoninterest : Nat
  productionInterestAfterAllocation : Nat
  longLife : Bool
  productionMonthsExcludingExceptedAging : Nat
  productionEstimatedCost : Nat

def small (x : Production) := !x.shelter && Interest.small x.prior

def covered (x : Production) :=
  x.producedRealOrTangiblePersonal || x.acquiredInventoryPropertyForResale

def excluded (x : Production) := small x || x.specialStatutoryExceptionApplies

def interest (x : Production) :=
  x.producedRealOrTangiblePersonal && (x.longLife || x.productionMonthsExcludingExceptedAging > 24 ||
    (x.productionMonthsExcludingExceptedAging > 12 && x.productionEstimatedCost > 1000000))

def additionalInterest (x : Production) := if interest x then x.productionInterestAfterAllocation else 0

def cost (x : Production) := x.directCost+x.allocableIndirectNoninterest+additionalInterest x

def uniform (x : Production) :=
  if covered x && !excluded x then cost x else 0

/-- Dollar capitalization under this section only. The result zero
    does not waive §§263 and 471. -/
def inventory : Article "US:263A" :=
  ⟨checked covered excluded cost (fun _ => 0) uniform (by
    intro x h; cases t : excluded x <;> simp [uniform,h,t])⟩
def state : Article "CA:24422.3" := ⟨inventory.rule⟩

theorem shelter (x : Production) (s : x.shelter = true) (p : covered x = true)
    (n : x.specialStatutoryExceptionApplies = false) : uniform x = cost x := by
  simp [uniform,excluded,small,s,p,n]

inductive Method where
  | normal | nonIncidental | conformsAFS | conformsBooksWithoutAFS
  deriving DecidableEq

def inventoryException (m : Method) (x : Production) := small x && m != .normal

def books : Article "US:471" := ⟨direct (fun _ : Production × Method => true)
    (fun p => inventoryException p.2 p.1)⟩
def stateBooks : Article "CA:24701" := ⟨books.rule⟩
def stateCash : Article "CA:24654" := ⟨Interest.cashMethod.rule⟩

inductive PersonalTest where
  | method (x : Interest.Method)
  | uniform (x : Production)
  | inventory (x : Production) (m : Method)

def stateSmall : Article "CA:17563.51" := ⟨direct (fun _ : PersonalTest => true)
  (fun a => match a with
    | .method m => !Interest.mustChange m
    | .uniform x => small x
    | .inventory x m => inventoryException m x)⟩

end TaxLaw.Overhead
