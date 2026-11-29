import TaxLaw.FilmReturn

namespace TaxLaw.Marketplace
open SourceReading TaxCode.Individual Lean

inductive PovertyRegion where
  | continental | alaska | hawaii
  deriving ToJson, FromJson, Repr, DecidableEq

def poverty (zone : PovertyRegion) (size : Nat) : Nat :=
  match zone with
  | .continental => (D.fpl2024 size).toNat
  | .alaska => 18810 + 6730*(size-1)
  | .hawaii => 17310 + 6190*(size-1)

structure Premium where
  enrolled : Nat
  silverBenchmark : Nat
  eligibleCoverageMonth : Bool
  advanced : Nat
  deriving ToJson, FromJson, Repr

def monthly (contribution : Nat) (p : Premium) :=
  if p.eligibleCoverageMonth then min p.enrolled (p.silverBenchmark-contribution) else 0

theorem monthly_ceiling (c : Nat) (p : Premium) :
    monthly c p ≤ p.enrolled ∧ (p.silverBenchmark ≤ c → monthly c p = 0) := by
  unfold monthly; split <;> omega

structure Policy where
  area : PovertyRegion
  months : List Premium
  incomeOfDependentsRequiredToFile : Int
  belowFPLGoodFaithMarketplaceEstimateAtLeast100 : Bool
  lawfullyPresentMedicaidBarredForStatus : Bool
  allowedSeparateUnderException : Bool
  monthly8962CoverageMinimumEssentialAPTCAndFamilyReviewed : Bool
  deriving Repr, ToJson, FromJson

def allAdvances (x : Policy) := (x.months.map Premium.advanced).sum
def needsException (q : Policy) (income fpl : Nat) :=
  income < fpl && !(q.lawfullyPresentMedicaidBarredForStatus ||
    (q.belowFPLGoodFaithMarketplaceEstimateAtLeast100 && 0 < allAdvances q))

def acceptedPolicy (q : Policy) :=
  q.monthly8962CoverageMinimumEssentialAPTCAndFamilyReviewed &&
    q.months.length == 12 && q.months.all (fun p => p.advanced ≤ p.enrolled)

structure Monthly where
  povertyLine : Nat
  householdIncome : Nat
  percentLine5 : Nat
  figureBP : Nat
  contributionEach : Nat
  allowedEach : List Nat
  totalAdvanced : Nat
  repaymentCap : Option Nat
  deriving DecidableEq, Repr, ToJson

def worksheet (p : Policy) (h : Household) (otherDependent : Bool) (agiBefore2555 taxableSS : Int) :=
  let f := poverty p.area (h.persons + h.dependents.length)
  let family := (agiBefore2555 + h.taxExemptInterest + h.socialSecurity -
    taxableSS + p.incomeOfDependentsRequiredToFile).toNat
  let pct := D.ptcLine5 f family
  let rate := (D.ptcFigure pct).toNat
  let share := DRD.ratio 1 12 (DRD.ratio rate 10000 family)
  let eligible := !h.canBeClaimedAsDependent && !otherDependent &&
    (h.filing != .mfs || p.allowedSeparateUnderException) && !needsException p family f
  let line := p.months.map (fun u => if eligible then monthly share u else 0)
  let cap := (D.repaymentCap2025 (h.filing == .single) pct).map Int.toNat
  Monthly.mk f family pct.toNat rate share line (allAdvances p) cap

def useCredits (f : Filing) (m : Monthly) :=
  Personal.health f m.povertyLine m.householdIncome m.allowedEach.sum m.totalAdvanced

def reconcile (p : Policy) : Personal.PremiumMethod :=
  fun x h magi ss => useCredits h.filing (worksheet p h x.base.california.spouseDependent magi ss)

structure Bundle where
  person : Personal.Input
  policy : Policy
  deriving Repr, ToJson, FromJson

structure Covered where
  lines : Monthly
  taxes : Personal.Output
  deriving Repr, ToJson

/-- An explicit monthly Form 8962 replaces the annualized path. No
    itemized medical deductions or self-employed premiums here. -/
def insured (b : Bundle) : Except String Covered := do
  let (x,q) := (b.person,b.policy)
  let y := x.base.household
  if y.marketplacePremium != 0 || y.benchmarkPremium != 0 ||
      x.credits.premiumAdvances != 0 || !acceptedPolicy q ||
      y.medicalExpenses != 0 || y.seIncome != 0 || x.selfEmployment?.isSome || y.canBeClaimedAsDependent ||
      (y.filing == .mfs && !q.allowedSeparateUnderException) then
    throw "Use exactly twelve verified monthly columns. Check family allocation, split policies, SEHI, MFS, immigration and other coverage"
  let a ← Personal.prepare x
  let h := withScheduleCQbi a.h
  let m := Personal.agiSteps x h
  let w := worksheet q h a.state.spouseDependent m.agi m.ss
  let u ← Personal.calculateWith (reconcile q) x
  if u.federal.line.ptc != w.allowedEach.sum || u.federal.audit.health.repayment !=
      (useCredits h.filing w).repayment then throw "Form 8962 does not reconcile with Form 1040"
  return ⟨w,u⟩

def monthByMonth : Article "US:36B" :=
  ⟨direct (fun b => acceptedPolicy b.policy) insured⟩

theorem unchanged_state (x : Personal.Input) (p : Personal.Prepared) (q : Policy) (i j : Bool) :
    (Personal.finish x p (Personal.federalWith (reconcile q) x p i)).california =
      (Personal.finish x p (Personal.federal x p j)).california := by rfl

def benchmark (salary : Nat) (estimate := false) : Bundle :=
  let base := {California.Examples.worker with wages := salary}
  let months := List.replicate 6 (Premium.mk 670 550 true 500) ++
    List.replicate 6 (Premium.mk 630 600 true 500)
  ⟨ResidencyFlow.blank base .resident,⟨.continental,months,0,estimate,false,false,true⟩⟩

def summaryAt (salary : Nat) (estimate := false) :=
  let c := benchmark salary estimate
  useCredits .single (worksheet c.policy c.person.base.household false salary 0)

theorem crossing_four_hundred :
    (summaryAt 60239).repayment = 1625 ∧ (summaryAt 60240).repayment = 4224 ∧
    (summaryAt 15059 false).premiumCredit = 0 ∧ (summaryAt 15059 true).premiumCredit = 6900 :=
  by decide +kernel

end TaxLaw.Marketplace
