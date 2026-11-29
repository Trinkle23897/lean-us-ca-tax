import California.Year

/-! Ordinary ad valorem levy on one full assessment unit. Assessment inputs
    are dollars, output amounts are cents. The tax rate area, eligibility,
    appraisal, debt levy and direct assessments are external facts. -/
namespace California.Property
open Lean

/-- General §60 test, after determining the substance of the transfer. -/
-- RTC 60 62 63
def ownershipChange (present beneficial equivalent interspousal otherExclusion : Bool) :=
  present && beneficial && equivalent && !interspousal && !otherExclusion

inductive Base where
  | continuing (previousFactoredDollars additionValue : Nat)
  | newlyEstablished (appraisedBaseDollars : Nat)
  deriving FromJson, ToJson, Repr

/-- 2025 lien date, BOE LTA 2024/053. For additions enter only the newly
    constructed part. Previous value excludes any retired improvements.
    A prior Prop 8 temporary market reduction is never the carry-forward base. -/
-- RTC 50 51 71 110.1
def factoredCents : Base → Nat
  | .continuing previous addition => 102 * previous + 100 * addition
  | .newlyEstablished appraised => 100 * appraised

-- RTC 51 110 135
def assessedCents (b : Base) (marketDollars : Nat) :=
  min (factoredCents b) (100 * marketDollars)

theorem assessed_bounds (b : Base) (market : Nat) :
    assessedCents b market ≤ factoredCents b ∧ assessedCents b market ≤ 100 * market := by
  unfold assessedCents; omega

/-- A restoration following a temporary reduction can exceed 2% of the
    previously enrolled value, even though the factored base grows by 2%. -/
theorem rebound :
    assessedCents (.continuing 500000 0) 540000 = 51000000 ∧
    51000000 > 102 * 400000 := by decide +kernel

inductive Exemption where
  | none
  | homeowner
  | homeownerLate
  | disabledVeteran (income : Nat) (claimedLowIncome : Bool)
  | established (eligibleDollars : Nat)
  deriving FromJson, ToJson, Repr

/-- Entire qualifying dwelling and timely veteran claim. For partial
    ownership use a separately established exempt amount. -/
-- RTC 205.5 218 275
def exemptCents (e : Exemption) (assessed : Nat) :=
  let cap := match e with
    | .none => 0
    | .homeowner => 700000
    | .homeownerLate => min 560000 (ppm assessed 800000)
    | .disabledVeteran income filed =>
      if filed && income ≤ 78718 then 26295000 else 17529800
    | .established v => v * 100
  min cap assessed

structure RealProperty where
  base : Base
  marketDollars : Nat
  exemption : Exemption
  approvedDebtRatePPM : Nat
  directAssessmentCents : Nat
  deriving FromJson, ToJson, Repr

structure Bill where
  factoredCents : Nat
  assessedCents : Nat
  exemptCents : Nat
  taxableCents : Nat
  basicCents : Nat
  debtCents : Nat
  directCents : Nat
  totalCents : Nat
  deriving ToJson, Repr

/-- Article XIII A §1 basic levy, plus eligible debt and direct charges.
    Debt is rounded in aggregate, local bills can round component by component. -/
-- RTC 93
def bill (r : RealProperty) : Bill :=
  let assessed := assessedCents r.base r.marketDollars
  let exempt := exemptCents r.exemption assessed
  let taxable := assessed - exempt
  let basic := ppm taxable 10000
  let debt := ppm taxable r.approvedDebtRatePPM
  ⟨factoredCents r.base, assessed, exempt, taxable, basic, debt, r.directAssessmentCents,
    basic + debt + r.directAssessmentCents⟩

theorem base_accounted (r : RealProperty) :
    (bill r).exemptCents + (bill r).taxableCents = (bill r).assessedCents := by
  dsimp only [bill, exemptCents]; omega

/-- Already eligible family home or farm, per applicable unit and claim.
    This computes the new base, with later market reviews separate. -/
-- RTC 63.2
def intergenerational (date : Date) (originalBase value : Nat) : Option Nat :=
  if !date.valid2025 then none else
  let limit := if date.month*100 + date.day < 216 then 1022600 else 1044586
  some (originalBase + (value - (originalBase + limit)))

inductive Timing where
  | beforeOrSame | firstYear | secondYear
  deriving FromJson, ToJson, Repr

/-- Statutory time window and residence, disability, disaster or age claims
    must already be established. The 105% / 110% adjustments follow BOE. -/
-- RTC 69.6
def replacement (eligibleDisaster : Bool) (priorUses : Nat) (timing : Timing)
    (oldBase oldMarket newMarket : Nat) : Option Nat :=
  if !eligibleDisaster && priorUses ≥ 3 then none else
  let pct := match timing with | .beforeOrSame => 100 | .firstYear => 105 | .secondYear => 110
  some (oldBase + (newMarket - (oldMarket * pct + 50)/100))

theorem boe_replacement : replacement false 0 .firstYear 100000 400000 600000 =
    some 280000 := by decide +kernel

theorem february_limit :
    intergenerational ⟨2025,2,15⟩ 200000 1400000 = some 377400 ∧
    intergenerational ⟨2025,2,16⟩ 200000 1400000 = some 355414 := by decide +kernel

/-- Event month, already shifted to the following first of the month for
    the statutory factors. Returns current and forthcoming roll percentages. -/
-- RTC 75.41
def supplemental (event : Date) : Option (Nat × Nat) :=
  if !event.valid2025 then none else
  let current := #[42,33,25,17,8,0,92,83,75,67,58,50][event.month-1]!
  some (current, if event.month ≤ 6 then 100 else 0)

/-- Ordinary county documentary transfer levy if adopted. The city's statutory
    half-rate levy is creditable against the county levy. Charter levies vary. -/
-- RTC 11911
def deedTaxCents (considerationCents continuingLienCents : Nat) :=
  let value := considerationCents - continuingLienCents
  if value ≤ 10000 then 0 else 55 * ((value+49999)/50000)

theorem deed_edges : deedTaxCents 10000 0 = 0 ∧ deedTaxCents 10001 0 = 55 ∧
    deedTaxCents 50001 0 = 110 ∧ deedTaxCents 50001 1 = 55 := by decide +kernel

/-- Ordinary secured roll first/second installment, in cents. -/
-- RTC 2605 2606 2701
def installments (real personal : Nat) (oddCentToSecond splitPersonal : Bool) : Nat × Nat :=
  let split := real + if splitPersonal then personal else 0
  let first := (split + if oddCentToSecond then 0 else 1)/2
  (first + if splitPersonal then 0 else personal, split-first)

theorem installments_preserve (real personal : Nat) (odd both : Bool) :
    let p := installments real personal odd both
    p.1 + p.2 = real + personal := by
  cases odd <;> cases both <;> simp [installments] <;> omega

/-- Dates after adjustments for holidays, cancellation, restoration and
    county policy are supplied. Actual cost for a delinquent second installment. -/
-- RTC 2617 2618 2621
def delinquencyCents (unpaid actualCost : Nat) (second : Bool) :=
  ppm unpaid 100000 + if second then min 5500 actualCost else 0

/-- One post-1983 defaulted parcel and one cohort of defaulted taxes. -/
-- RTC 4102 4103
def redeemCents (tax penalties costs months : Nat) :=
  tax + penalties + costs + ppm tax (months * 15000) + 1500

end California.Property
