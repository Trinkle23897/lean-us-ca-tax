import California.Property

namespace California.Property
open Lean

/-- Sufficient lead time for the particular hearing. A stipulation is an
    actual agreement with the necessary parties, not a unilateral request. -/
-- RTC 1605.6
def hearingNotice (reset : Bool) (stipulated : Option Nat) (leadDays : Nat) :=
  let usual := if reset then 10 else 45
  decide (min usual (stipulated.getD usual) ≤ leadDays)

-- RTC 1609.4
def higherAssessmentNotice (proposed rollValue leadDays : Nat) (informedValueAndEvidence : Bool) :=
  proposed ≤ rollValue || (leadDays ≥ 10 && informedValueAndEvidence)

/-- One necessary aggregate constraint on levies under the multicounty
    tentative-full-value method, not a general authorization. -/
-- RTC 2134
def aggregateCeiling (actualAtEachRate hypotheticalAtMaximum : List Nat) :=
  actualAtEachRate.length == hypotheticalAtMaximum.length &&
    actualAtEachRate.sum ≤ hypotheticalAtMaximum.sum

/-- Ordinary annual attachment point, in local time, year of the July start. -/
-- RTC 2192
def lienDate (fiscalStartYear : Nat) : Date × Nat := (⟨fiscalStartYear, 1, 1⟩, 1)

/-- Only the general waiting period. Elapsed years exclude tolling. Local
    extensions, exceptions, installment agreements and notice are separate. -/
-- RTC 3691
def saleWaitElapsed (threeYearClass : Bool) (years : Nat) :=
  decide (years ≥ if threeYearClass then 3 else 5)

/-- Ordinary, non-discounted certificate sale. §4528(c) exceptions and
    §4527 resale procedures are outside this predicate. -/
-- RTC 4528
def certificateBar (rollOK publicOwner bulk hazard bankruptcy condemnation : Bool)
    (assignedCents bidCents : Nat) :=
  !rollOK || publicOwner || (!bulk && assignedCents < 10000) || hazard ||
    bankruptcy || condemnation || bidCents < assignedCents

-- RTC 4703 4703.2
def reserveThreshold (alternative : Bool) (reserve secured delinquent : Nat) :=
  if alternative then decide (4*reserve ≥ delinquent) else decide (100*reserve ≥ secured)

/-- §5097(a)(2) ordinary claim. Anniversary dates, notices and extensions
    are civil days already determined, with absent events represented by none. -/
-- RTC 5097
def refundDeadline (fourYearAnniversary : Nat) (notice2635Anniversary agreed notice4836 : Option Nat) :=
  max (max fourYearAnniversary (notice2635Anniversary.getD 0))
    (max (agreed.getD 0) ((notice4836.map (·+60)).getD 0))

theorem refund_notice_protected (four n : Nat) (a b : Option Nat) :
    n+60 ≤ refundDeadline four a b (some n) := by
  simp only [refundDeadline, Option.map_some, Option.getD_some]; omega

-- RTC 129 219 5391
def aircraft (inventory : Bool) (assessedCents personalPropertyRate : Nat) :=
  if inventory then 0 else ppm assessedCents personalPropertyRate

/-- Classes determined under §§5701–5720.6. -/
inductive Racehorse where
  | stallion (studFeeDollars : Nat)
  | broodmare (stakesProducing producing stakesWinning : Bool)
  | active (priorWinningsDollars : Nat)
  | other (stakesYearlingOrTwoOrThree : Bool)
  deriving ToJson, FromJson, Repr

-- RTC 5721 5722
def racehorseTax (caDomicile : Bool) (age : Nat) (horse : Racehorse) : Nat :=
  if !caDomicile then 0 else
  let ageClass := fun (a b : Nat) => if age ≤ 12 then a else b
  match horse with
  | .stallion fee =>
    if fee ≥ 10000 then ageClass 1000 650 else if fee ≥ 7500 then ageClass 750 500 else
    if fee ≥ 5000 then ageClass 500 330 else if fee ≥ 3000 then ageClass 300 200 else
    if fee ≥ 1500 then ageClass 150 100 else if fee ≥ 1000 then ageClass 100 65
    else ageClass 75 50
  | .broodmare stakes producing won =>
    if stakes || (won && producing) then ageClass 75 50
    else if producing then ageClass 40 28
    else if won then ageClass 35 25 else ageClass 20 12
  | .active won =>
    if won ≥ 100000 then 150 else if won ≥ 50000 then 100 else if won ≥ 25000 then 60 else 40
  | .other special => if special then 35 else 20

/-- Undamaged locally assessed manufactured home after the base year. -/
-- RTC 5811 5813
def manufactured (previousDollars marketDollars exemptValueCents ratePPM : Nat) :=
  ppm (assessedCents (.continuing previousDollars 0) marketDollars - exemptValueCents) ratePPM

/-- Annual hearing and specified participation required by §5906(d). -/
-- RTC 5906
def advocateHearing (publicHearings : Nat) (assessors agencies taxpayers report remedies : Bool) :=
  publicHearings > 0 && assessors && agencies && taxpayers && report && remedies

end California.Property
