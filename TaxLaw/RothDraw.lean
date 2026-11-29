import TaxLaw.RothDeposit

namespace TaxLaw.Retirement
open Lean SourceReading
open California (Date)

structure RothFacts where
  designatedEmployerPlan : Bool
  firstContributionTaxYear : Nat
  transferFromEarlierDesignatedTaxYear : Option Nat
  correctedExcess : Bool
  born : Date
  distributed : Date
  disabledOrAfterDeath : Bool
  specialPurposeIRA : Bool
  deriving Repr, ToJson, FromJson
def rothStart (q : RothFacts) :=
  let start := q.firstContributionTaxYear
  if !q.designatedEmployerPlan then start
  else min start (q.transferFromEarlierDesignatedTaxYear.getD start)
def rothEligible (q : RothFacts) :=
  !q.correctedExcess && rothStart q + 5 ≤ q.distributed.year &&
    ((ISO.afterMonths q.born 714).stamp ≤ q.distributed.stamp ||
      q.disabledOrAfterDeath || (q.specialPurposeIRA && !q.designatedEmployerPlan))
def designatedDistribution : Article "US:402A" :=
  ⟨direct (fun x => x.designatedEmployerPlan) rothEligible⟩
theorem special_purpose_not_designated (q : RothFacts) (d : q.designatedEmployerPlan) :
    rothEligible q = rothEligible {q with specialPurposeIRA := false} := by
  simp [rothEligible,rothStart,d]

-- Store the remaining amounts year by year *after* earlier payouts.
-- Within each conversion year, the previously taxable portion is first.
structure Conversion where
  year : Nat
  basisRemaining : Nat
  previouslyTaxedFederal : Nat
  previouslyTaxedState : Nat
  deriving DecidableEq, Repr, ToJson, FromJson

structure Slices where
  conversionsUsed : Nat
  earnings : Nat
  withinWindowPreviouslyTaxed : Nat
  deriving DecidableEq, Repr, ToJson

def layers (state : Bool) (draw : Nat) : List Conversion → Slices
  | [] => ⟨0,draw,0⟩
  | x::xs =>
    let take := min x.basisRemaining draw
    let prev := if state then x.previouslyTaxedState else x.previouslyTaxedFederal
    let recent := if x.year+5 > 2025 then min take prev else 0
    let more := layers state (draw-take) xs
    ⟨take+more.conversionsUsed,more.earnings,recent+more.withinWindowPreviouslyTaxed⟩

theorem roth_fifo (ca : Bool) (amount : Nat) (years : List Conversion) :
    let r := layers ca amount years
    r.conversionsUsed + r.earnings = amount ∧
    r.withinWindowPreviouslyTaxed ≤ r.conversionsUsed ∧
    r.earnings = amount-(years.map Conversion.basisRemaining).sum := by
  induction years generalizing amount with
  | nil => simp [layers]
  | cons x xs ih =>
    specialize ih (amount-min x.basisRemaining amount)
    dsimp only [layers] at *
    simp only [List.map_cons,List.sum_cons]
    split <;> omega

def sequenceOK (prior : Nat) : List Conversion → Bool
  | [] => true
  | x::xs => prior < x.year && x.year ≤ 2025 &&
    max x.previouslyTaxedFederal x.previouslyTaxedState ≤ x.basisRemaining &&
    sequenceOK x.year xs

structure RothOwner where
  personal : Personal.Input
  primary : RothFacts
  regularContributionsRemaining : Nat
  conversionBalances : List Conversion
  amount : Nat
  eligibleLiveOrdinaryRothNoAdditionalExceptionsOrPriorRecapture : Bool
  deriving Repr, ToJson, FromJson

structure Allocation where
  qualified : Bool
  fromContributions : Nat
  fromConversions : Nat
  taxableEarnings : Nat
  federalPenaltyBase : Nat
  californiaPenaltyBase : Nat
  tax5329 : Nat
  tax3805P : Nat
  deriving Repr, ToJson, DecidableEq

def allocate (q : RothOwner) : Allocation :=
  let x := q.primary
  let c := min q.regularContributionsRemaining q.amount
  let us := layers false (q.amount-c) q.conversionBalances
  let ca := layers true (q.amount-c) q.conversionBalances
  let qualified := rothEligible x
  let exempt := qualified || x.disabledOrAfterDeath || (ISO.afterMonths x.born 714).stamp ≤ x.distributed.stamp
  let agi := if qualified then 0 else us.earnings
  let federal := if exempt then 0 else agi+us.withinWindowPreviouslyTaxed
  let state := if exempt then 0 else agi+ca.withinWindowPreviouslyTaxed
  ⟨qualified,c,us.conversionsUsed,agi,federal,state,(federal+5)/10,(state+20)/40⟩

theorem qualified_tax_zero (q : RothOwner) (ok : rothEligible q.primary) :
    (allocate q).taxableEarnings = 0 ∧ (allocate q).tax5329 = 0 ∧ (allocate q).tax3805P = 0 := by
  simp [allocate,ok]

structure RothTax where
  figures : Allocation
  owner : Personal.Output
  combinedAfterRecapture : Int
  deriving Repr, ToJson
def payRoth (q : RothOwner) : Except String RothTax := do
  let p := q.personal
  let x := q.primary
  if !resident p || !q.eligibleLiveOrdinaryRothNoAdditionalExceptionsOrPriorRecapture ||
    !validDates p x.born x.distributed || x.firstContributionTaxYear > 2025 ||
    x.firstContributionTaxYear < max x.born.year 1998 ||
    !sequenceOK (max 2020 (x.firstContributionTaxYear-1)) q.conversionBalances ||
    x.transferFromEarlierDesignatedTaxYear.isSome || x.correctedExcess ||
    x.designatedEmployerPlan || x.specialPurposeIRA then
    throw "Use one living Roth IRA owner with annual net balances, recent conversions and no other exceptions. Review older FTB 3805P conversion years, first homes, deceased owners and designated Roth accounts separately."
  let z := allocate q
  let h := {p.base.household with iraDistributions := (z.taxableEarnings:Int)}
  let y ← Personal.calculate {p with base := {p.base with household := h}}
  return ⟨z,y,y.netTax+z.tax5329+z.tax3805P⟩

def form5329 (newBasis : Nat := 0) : RothOwner :=
  ⟨forOwner 42,⟨false,2021,none,false,⟨1983,3,1⟩,⟨2025,6,1⟩,false,false⟩,
    4000,[⟨2021,20000,15000,15000-newBasis⟩,⟨2022,10000,7000,7000⟩],33000,true⟩
def fifthYear (start : Nat) : RothOwner :=
  let q := form5329 0
  {q with personal := forOwner 61, amount := 38000,
          primary := {q.primary with born := ⟨1964,3,1⟩, firstContributionTaxYear := start}}

theorem form5329_line1 :
    let q := allocate (form5329 0)
    q.fromConversions = 29000 ∧ q.taxableEarnings = 0 ∧
    q.federalPenaltyBase = 22000 ∧ q.tax5329 = 2200 ∧ q.tax3805P = 550 := by decide +kernel
end TaxLaw.Retirement
