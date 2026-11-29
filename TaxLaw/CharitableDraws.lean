import TaxLaw.RequiredDraws

namespace TaxLaw.Retirement
open Lean
open California (Date)

structure Gift where
  trusteeToEligibleOutrightPublicCharity : Bool
  amount : Nat
  deductions219StartingYear70half : Nat
  pastExclusionReductions : Nat
  deriving Repr, ToJson, FromJson

def eligibleQCD (g : Gift) (birth received : Date) :=
  let attained := ISO.afterMonths birth 846
  g.trusteeToEligibleOutrightPublicCharity && attained.valid && attained.stamp ≤ received.stamp
def offsetQCD (g : Gift) := g.deductions219StartingYear70half-g.pastExclusionReductions
def beforeOffset (g : Gift) (birth received : Date) :=
  if eligibleQCD g birth received then min 108000 g.amount else 0
def excluded (g : Gift) (birth received : Date) := beforeOffset g birth received-offsetQCD g

theorem single_use (g : Gift) (b d : Date) :
    excluded g b d + (g.amount-excluded g b d) = g.amount ∧
    excluded g b d ≤ 108000 ∧
    min (beforeOffset g b d) (offsetQCD g)+excluded g b d = beforeOffset g b d := by
  unfold excluded beforeOffset; split <;> omega

structure Draw where
  personal : Personal.Input
  birth : Date
  donationPaidOn : Date
  paidCash2025 : Nat
  donation : Gift
  yearEnd2024BalancesCents : List Nat
  allUniformTableOwnedIRAsAdjustedNoPriorRMDOrOtherFlows : Bool
  zeroBasisIdenticalStatesDonationsFullyQualifyNoOtherAdjustments : Bool
  correction : Correction := {}
  deriving Repr, ToJson, FromJson

structure Annual where
  dueOn : Option Date
  distributionRequiredCents : Nat
  stillDueAfterDecemberCents : Nat
  shortfall2025Cents : Nat
  qcdExcluded : Nat
  giftOfferedForItemization : Nat
  reductionCarry : Nat
  taxableIRA : Nat
  windowEnds : Date
  ratePercent : Nat
  additionalFederal : Nat
  deriving Repr, DecidableEq, ToJson

def annual (x : Draw) : Annual :=
  let age := x.personal.base.household.head.age
  let needed := annualRequired age x.yearEnd2024BalancesCents
  let g := x.donation
  let total := x.paidCash2025+g.amount
  let missing := needed-total*100
  let pending := if age == 73 then missing else 0
  let short := missing - pending
  let e := excluded g x.birth x.donationPaidOn
  let w := x.correction
  ⟨due age,needed,pending,short,e,g.amount-e,offsetQCD g-beforeOffset g x.birth x.donationPaidOn,
   total-e,closes w,rate4974 w short,levy4974 w short⟩

theorem april_protected (x : Draw) (h : x.personal.base.household.head.age = 73) :
    (annual x).shortfall2025Cents = 0 ∧ (annual x).additionalFederal = 0 ∧
    (annual x).dueOn = some ⟨2026,4,1⟩ := by simp [annual,h,levy4974,due]

theorem qcd_meets_minimum (x : Draw)
    (h : annualRequired x.personal.base.household.head.age x.yearEnd2024BalancesCents
        ≤ x.donation.amount*100) :
    (annual x).shortfall2025Cents = 0 := by simp only [annual]; omega

structure Notice where
  report : Annual
  owner : Personal.Output
  combinedWithFederalExcise : Int
  deriving ToJson, Repr
def settleDraw (x : Draw) : Except String Notice := do
  let p := x.personal
  let h := p.base.household
  let g := x.donation
  let w := x.correction
  let days := [w.deficiencyNotice,w.assessment,w.samePlanCorrectedOn,w.reducedReturnSubmitted]
  if !x.allUniformTableOwnedIRAsAdjustedNoPriorRMDOrOtherFlows ||
    !x.zeroBasisIdenticalStatesDonationsFullyQualifyNoOtherAdjustments || !resident p ||
    h.head.age < 61 || !validDates p x.birth x.donationPaidOn ||
    !(ISO.afterMonths x.birth 846).valid || p.donations?.isSome ||
    g.deductions219StartingYear70half < g.pastExclusionReductions ||
    h.iraContributions != 0 || x.yearEnd2024BalancesCents.isEmpty ||
    !days.all (fun d => d.all fun t => t.valid && t.year ≥ 2026) ||
    (w.samePlanCorrectedOn.isNone && w.amountCorrectedCents > 0) then
    throw "Use adjusted prior December balances, one live owner, same Table III and no earlier unpaid distribution. Exclude younger sole spouse, inherited, split interests, active SEP/SIMPLE, basis, later cash and partial waivers."
  let a := annual x
  if 0 < w.amountCorrectedCents && w.amountCorrectedCents < a.shortfall2025Cents then
    throw "Determine any partial correction or reduction for each shortfall separately."
  let next := {h with iraDistributions := a.taxableIRA, charitableCash := h.charitableCash + a.giftOfferedForItemization}
  let y ← Personal.calculate {p with base := {p.base with household := next}}
  return ⟨a,y,y.netTax+a.additionalFederal⟩

def shortIRA (age : Nat) (correction : Correction := {}) : Draw :=
  ⟨forOwner age,⟨2025-age,2,4⟩,⟨2025,8,4⟩,5000,⟨true,2000,0,0⟩,
    [12600000,12900000],true,true,correction⟩
def fixIRA (late : Bool) : Draw :=
  shortIRA 74 {
    samePlanCorrectedOn := some ⟨2026,6,9⟩,amountCorrectedCents := 300000,
    deficiencyNotice := some ⟨2026,7,11⟩,reducedReturnSubmitted := some ⟨2026,7,if late then 12 else 10⟩}
def waiverIRA : Draw := shortIRA 74 {reasonableErrorStepsAndFullWaiverGranted := true}
def charityIRA (early : Bool) : Draw :=
  {shortIRA 70 with donation := ⟨true,15000,0,0⟩, donationPaidOn := ⟨2025,8,if early then 3 else 4⟩}
def charityLimit : Draw := {shortIRA 74 with donation := ⟨true,109000,10000,4000⟩}
end TaxLaw.Retirement
