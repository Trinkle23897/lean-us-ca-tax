import TaxLaw.InterestReturn

namespace TaxLaw.Interest
open Lean TaxCode.Individual

/-! §163(h)(4), 2025 instructions for Schedule 1-A IV. Keep borrower
    and lender obligations separate. Inputs contain no actual VIN.
    Business/trade and production use exclude service as an employee. -/
inductive CarKind where
  | car | minivan | van | suv | pickup | motorcycle | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure Car where
  kind : CarKind
  originalUseByBorrower : Bool
  primarilyPublicRoadNotOnlyRails : Bool
  wheels : Nat
  cleanAirTitleII : Bool
  ratingLbs : Nat
  finalAssemblyCompleteInUS : Bool
  deriving Repr, ToJson, FromJson

def vehicle (c : Car) : Bool :=
  c.kind != .other && c.originalUseByBorrower && c.primarilyPublicRoadNotOnlyRails &&
    c.wheels ≥ 2 && c.cleanAirTitleII && c.ratingLbs < 14000 && c.finalAssemblyCompleteInUS

inductive Financing where
  | purchase | fleet | commercialOnly | lease | salvageTitle | scrapOrParts
  deriving DecidableEq, Repr, ToJson, FromJson

structure Origin where
  year : Nat
  date : Date
  car : Car
  typeOfFinancing : Financing
  firstLienOnCar : Bool
  related267or707 : Bool
  expectedPersonalBpsAtOrigination : Nat
  deriving Repr, ToJson, FromJson

def carYears (y : Nat) : Bool := 2025 ≤ y && y ≤ 2028

def qualifyingOrigin (p : Origin) :=
  carYears p.year && p.date.valid && 2025 ≤ p.date.year && p.date.year ≤ p.year &&
    vehicle p.car && p.typeOfFinancing == .purchase && p.firstLienOnCar &&
    !p.related267or707 && 5000 < p.expectedPersonalBpsAtOrigination &&
    p.expectedPersonalBpsAtOrigination ≤ 10000

theorem car_exclusions (p : Origin) (h :
    p.car.ratingLbs ≥ 14000 ∨ p.expectedPersonalBpsAtOrigination ≤ 5000 ∨
    p.typeOfFinancing ≠ .purchase ∨ p.related267or707 = true ∨
    p.date.year < 2025 ∨ p.year > 2028) : qualifyingOrigin p = false := by
  apply Bool.eq_false_iff.mpr
  intro q
  simp only [qualifyingOrigin,carYears,vehicle,Bool.and_eq_true,Bool.not_eq_true',
    beq_iff_eq,decide_eq_true_eq] at q
  grind

structure CarRefinance where
  date : Date
  firstLienOnSame : Bool
  relatedCreditor : Bool
  eligiblePriorPrincipal : Nat
  principalNow : Nat
  /-- Interest actually traced to the new loan's eligible principal. -/
  chargedOnEligible : Nat
  deriving Repr, ToJson, FromJson

def newPrincipal (r : CarRefinance) :=
  if r.firstLienOnSame && !r.relatedCreditor then min r.eligiblePriorPrincipal r.principalNow else 0

def newInterest (r : CarRefinance) :=
  if newPrincipal r > 0 then r.chargedOnEligible else 0

theorem car_refinancing (r : CarRefinance) :
    newPrincipal r ≤ r.eligiblePriorPrincipal ∧ newPrincipal r ≤ r.principalNow ∧
    (r.firstLienOnSame = false ∨ r.relatedCreditor = true → newInterest r = 0) := by
  unfold newInterest newPrincipal
  split <;> simp_all; omega

structure AutoLoan where
  key : Nat
  origin : Origin
  taxpayerIncurredDebt : Bool
  successorOnDeathMaintainsFirstLien : Bool
  vinOnReturn : Bool
  /-- After eliminating interest on negative equity, liability insurance
      or unrelated additions. Eligible customarily financed APV costs
      and taxes are included. No amount here belongs to the new loan. -/
  allocableOriginalInterest : Nat
  refinancing : Option CarRefinance
  claimedElsewhere : Nat
  tracingAndOriginalFactsReviewed : Bool
  deriving Repr, ToJson, FromJson

def possible (p : AutoLoan) :=
  p.allocableOriginalInterest + (p.refinancing.map newInterest).getD 0

def usable (p : AutoLoan) : Bool :=
  qualifyingOrigin p.origin && (p.taxpayerIncurredDebt || p.successorOnDeathMaintainsFirstLien) &&
    p.vinOnReturn

def carPaid (p : AutoLoan) := if usable p then possible p - p.claimedElsewhere else 0

theorem once_per_auto (p : AutoLoan) (h : p.claimedElsewhere ≤ possible p) :
    (p.vinOnReturn = false → carPaid p = 0) ∧
    (usable p = true → carPaid p + p.claimedElsewhere = possible p) := by
  refine ⟨?_,?_⟩
  · intro no; simp [carPaid,usable,no]
  · intro yes; simp only [carPaid,yes,↓reduceIte]; omega

structure AutoClaim where
  taxpayer : Personal.Input
  loans : List AutoLoan
  deriving Repr, ToJson, FromJson

structure AutoAllowed where
  tracedByVehicle : List Nat
  onSchedule1A : Int
  owner : Personal.Output
  deriving Repr, ToJson

def autoReturn (c : AutoClaim) : Except String AutoAllowed := do
  let x := c.taxpayer
  let h := x.base.household
  if h.carLoanInterest != 0 || (c.loans.map AutoLoan.key).eraseDups.length != c.loans.length then
    throw "Supply each car once, using distinct anonymous keys"
  for p in c.loans do
    if !p.tracingAndOriginalFactsReviewed || p.claimedElsewhere > possible p ||
        !p.origin.date.valid || p.origin.year != 2025 || p.origin.date.year > 2025 ||
        p.origin.expectedPersonalBpsAtOrigination > 10000 || p.origin.car.ratingLbs = 0 then
      throw "Review vehicle, VIN status, eligible purchase interest and amounts claimed elsewhere"
    if let some r := p.refinancing then
      if !r.date.valid || r.date.stamp < p.origin.date.stamp || r.date.year > 2025 then
        throw "Review dates of original and replacement loan"
  let traced := c.loans.map carPaid
  let k := {h with carLoanInterest := (traced.sum:Int)}
  let r := {x with base := {x.base with household := k}, elections := {x.elections with vinOnReturn := true}}
  let tax ← Personal.calculate r
  let magi := tax.federal.line.agi+tax.events.excludedWages
  return ⟨traced,B.carLoanDeduction k magi {vinReported := true},tax⟩

structure Lender where
  year : Nat
  inCourseOfBusiness : Bool
  fromIndividualOnSpecifiedLoan : Bool
  totalOnLoan : Nat
  made2025TotalAvailableToBorrowerByDeadline : Bool

def reportable (y : Lender) :=
  carYears y.year && y.inCourseOfBusiness && y.fromIndividualOnSpecifiedLoan && 600 ≤ y.totalOnLoan

def transition (y : Lender) := y.year == 2025 && y.made2025TotalAvailableToBorrowerByDeadline

inductive Notice where
  | noneDue
  | fullReturnAndStatement (nominalJanuary31 : Nat)
  | satisfiedNo6721or6722
  deriving DecidableEq, Repr

def reporting (p : Lender) :=
  if !reportable p then Notice.noneDue else if transition p then .satisfiedNo6721or6722
  else .fullReturnAndStatement ((p.year+1)*10000+131)

def loanSample (magi : Nat) (vin : Bool) : AutoClaim :=
  let c := Car.mk .pickup true true 4 true 13999 true
  let origin := Origin.mk 2025 ⟨2025,2,1⟩ c .purchase true false 10000
  let borrower := {Cases.baseline with
    base := {Cases.baseline.base with household := {Cases.baseline.base.household with wages := (magi:Int)}}}
  ⟨borrower,[⟨1,origin,true,false,vin,4200,none,0,true⟩]⟩

end TaxLaw.Interest
