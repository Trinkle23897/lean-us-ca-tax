import TaxLaw.TransferTax

/-! Whole-dollar FMVs and preceding gifts, cents for GST, credits
    and taxes. One immediate outright gift in the year, no other
    allocations this year, no previous GST on this property, no
    gift splitting or retained rights. U.S. individual donor. -/
namespace TaxLaw.GST
open Lean SourceReading

inductive Period where
  | annual (year : Nat)
  | quarter (year which : Nat)
  deriving DecidableEq

-- Valid dates only. The portion of 1932 through June 6 is outside.
def period (d : California.Date) : Option Period :=
  if d.year < 1932 || d.year ≥ 2025 ||
    (d.year == 1932 && (d.month < 6 || (d.month == 6 && d.day ≤ 6))) then none
  else if 1971 ≤ d.year && d.year ≤ 1981 then some (.quarter d.year ((d.month+2)/3))
  else some (.annual d.year)

theorem period_examples :
    period ⟨1932,6,6⟩ = none ∧ period ⟨1932,6,7⟩ = some (.annual 1932) ∧
    period ⟨1981,12,31⟩ = some (.quarter 1981 4) ∧
    period ⟨1982,1,1⟩ = some (.annual 1982) ∧ period ⟨2025,1,1⟩ = none := by decide +kernel

-- All marginal-rate breakpoints are whole dollars. Interpolate
-- inside the dollar and round the fractional cent half up.
def interpolate (tax : Nat → Nat) (cents : Nat) :=
  let n := cents / 100
  let base := tax n
  base + ((cents % 100) * (tax (n+1) - base) + 50)/100

def tentative := interpolate Wealth.tentativeCents

theorem integer_consistency (dollars : Nat) :
    tentative (dollars*100) = Wealth.tentativeCents dollars := by
  have step (f : Nat → Nat) : interpolate f (dollars*100) = f dollars := by simp [interpolate]
  exact step Wealth.tentativeCents

def giftDifference (prior currentCents : Nat) := tentative (prior+currentCents) - tentative prior
def aggregate (preceding : List (California.Date × Nat)) :=
  (preceding.filterMap (fun (d,n) => (period d).map fun _ => n)).sum

def annualGift : Article "US:2502" :=
  ⟨direct (fun _ => true) (fun a : List (California.Date × Nat) × Nat =>
    ("donor",giftDifference (aggregate a.1) a.2))⟩

def valuedGift (valueAtGiftDate fullConsideration : Nat) := valueAtGiftDate-fullConsideration
def giftAppraisal : Article "US:2512" :=
  ⟨direct (fun _ => true) (fun p : Nat × Nat => (valuedGift p.1 p.2,"statement under §7517"))⟩

inductive ValuationRequestor where
  | executorCh11 | donorCh12 | requiredFilerCh13 | other
  deriving DecidableEq

structure AppraisalRequest where
  itemValuationDeterminedOrProposed : Bool
  applicant : ValuationRequestor
  written : Bool
  requestDay : Nat
  determinationDay : Nat
  otherBindingLaw : Bool

def statementOwed (a : AppraisalRequest) :=
  a.itemValuationDeterminedOrProposed && a.applicant != .other && a.written

def valuationDeadline (a : AppraisalRequest) := max a.requestDay a.determinationDay + 45

theorem valuation_timing (a : AppraisalRequest) :
    a.requestDay + 45 ≤ valuationDeadline a ∧ a.determinationDay + 45 ≤ valuationDeadline a ∧
    (valuationDeadline a = a.requestDay+45 ∨ valuationDeadline a = a.determinationDay+45) := by
  unfold valuationDeadline; omega

def explanation : Article "US:7517" :=
  ⟨direct statementOwed (fun a => (valuationDeadline a,
    "Secretary must furnish requester written basis, computations and copies of any expert appraisals",
    if a.otherBindingLaw then "apply other law" else "method and value not binding on Secretary"))⟩

def addBack (taxableGiftCents : Nat) (e : Option Event) (taxImposedCents : Nat) :=
  if taxableGiftCents > 0 && e == some .directOther then taxableGiftCents + taxImposedCents
  else taxableGiftCents

theorem gross_up_iff (taxableGift taxDue : Nat) (e : Option Event) :
    addBack taxableGift e taxDue > taxableGift ↔
    taxableGift > 0 ∧ e = some .directOther ∧ taxDue > 0 := by
  unfold addBack; grind

def increased : Article "US:2515" :=
  ⟨direct (fun t : Nat × Option Event × Nat => t.1 > 0 && t.2.1 == some .directOther)
     (fun t => addBack t.1 t.2.1 t.2.2)⟩

structure Present where
  atGift : Nat
  consideration : Nat
  nonSpouse : Individual
  validOptOut : Bool
  earlierGSTAllocated : Nat
  taxablePriorPeriods : Nat
  priorCreditAtCurrentRatesCents : Nat
  availableDSUE : Nat
  deriving Repr, ToJson, FromJson

structure GiftResult where
  level : Int
  event : Option Event
  excludedAnnual : Nat
  beforeGrossUp : Nat
  allocatedNow : Nat
  gstUnused : Nat
  inclusionThousandths : Nat
  gstDueCents : Nat
  taxableGiftCents : Nat
  giftCreditCents : Nat
  giftDueCents : Nat
  combinedCents : Nat
  deriving Repr, DecidableEq, ToJson

def giftTo (g : Present) : GiftResult :=
  let value := valuedGift g.atGift g.consideration
  let n := generation g.nonSpouse
  let recipient := Person.natural n
  let raw := event ⟨value>0,false,recipient,false,false,false,false,false,recipient⟩
  let e := determined ⟨raw,false,false,0,n,false⟩
  let taxableGift := Wealth.taxable .nonSpouse value 0
  let annual := value - taxableGift
  let base := if e.isSome then value-zeroPortion ⟨true,annual,false,false,false⟩ else 0
  let unused := available g.earlierGSTAllocated
  let give := automatic (e.isSome && !g.validOptOut) unused base
  let ratio : Fraction := ⟨give,base⟩
  let gstTax := charge base (rate ratio)
  let next := addBack (100*taxableGift) e gstTax
  let inc := giftDifference (g.taxablePriorPeriods*100) next
  let credit := min inc (Wealth.maxCredit g.availableDSUE-g.priorCreditAtCurrentRatesCents)
  ⟨n,e,annual,taxableGift,give,unused-give,inclusion ratio,gstTax,next,credit,inc-credit,
    inc-credit+gstTax⟩

theorem conserved_exclusion (g : Present) :
    (giftTo g).allocatedNow + (giftTo g).gstUnused = available g.earlierGSTAllocated := by
  have eqn (b : Bool) (n k : Nat) : automatic b n k + (n - automatic b n k) = n := by
    unfold automatic; split <;> omega
  apply eqn

theorem dsue_not_gst (g : Present) (n : Nat) :
    (giftTo {g with availableDSUE := n}).gstDueCents = (giftTo g).gstDueCents := rfl

def present (g : Present) : Except String GiftResult := do
  if g.earlierGSTAllocated > Wealth.exclusion ||
    g.priorCreditAtCurrentRatesCents > min (Wealth.tentativeCents g.taxablePriorPeriods)
      (Wealth.maxCredit g.availableDSUE) then
    throw "Review prior taxable gifts, previously used credit and prior GST allocations"
  if g.nonSpouse.links.isEmpty && g.nonSpouse.overrideByRegulation.isSome then
    throw "Regulatory generation override requires family links"
  if g.nonSpouse.links.any (fun l => match l.family with
    | .transferorEverMarried => true | _ => false) then
    throw "Use a separate analysis for a spouse or former spouse"
  return giftTo g

def familyGift (orphan optOut : Bool) (dsue : Nat) : Present :=
  ⟨400000,0,grandchild orphan,optOut,13990000-190500,13990000,554180000,dsue⟩

theorem two_taxes :
    (giftTo (familyGift false false 0)).gstDueCents = 7620000 ∧
    (giftTo (familyGift false false 0)).combinedCents = 25908000 ∧
    (giftTo (familyGift true false 0)).combinedCents = 15240000 ∧
    (giftTo (familyGift false true 0)).combinedCents = 36576000 ∧
    (giftTo (familyGift false false 1000000)).combinedCents = 7620000 := by decide +kernel

-- One separable trust event. Include a *known* tax payment made
-- out of the trust as an additional taxable distribution. This
-- bounded model does not solve a recursive promise to pay all taxes.
structure FromTrust where
  occasion : Occasion
  excludedAs2503e : Bool
  previousGSTLevel : Option Int
  recipientLevel : Int
  effectsAvoidance : Bool
  property : Base
  applicableFraction : Fraction
  instrumentOverridesCh13 : Bool
  deriving Repr, ToJson, FromJson

structure TrustResult where
  assessed : Option Event
  obligation : Option Obligation
  valueBeforeExpenses : Nat
  principalSubject : Nat
  separateDistribution : Nat
  inclusionThousandths : Nat
  dueCents : Nat
  furtherTaxCents : Nat
  calendarYearDefaultDate : Option California.Date
  deriving Repr, DecidableEq, ToJson

def assessTrust (t : FromTrust) : Except String TrustResult := do
  let b := t.property
  let v := b.property
  let c := t.occasion
  if !c.sourceTrust || v.event == .directOther ||
    (v.event != .termination && (b.attributableDeductionsSimilarTo2053 != 0 ||
      v.allSimultaneousDeathTerminationsElect2032.isSome)) ||
    (v.event != .directTrust && v.grossEstateValueIncluding2032or2032A.isSome) ||
    (v.event != .distribution && (b.taxPaidByTrustOnDistribution != 0 ||
       b.recipientExpenseDeterminationCollectionRefund != 0)) then
    throw "Trust origin, valuation election or deduction does not match this type of event"
  let kind := event c
  if kind.isSome && kind != some v.event then
    throw "The tax base type differs from the independently classified event"
  if t.previousGSTLevel.isSome && !t.effectsAvoidance then
    let toPerson := if isDirect v.event then c.skipRecipientWithoutConduitForTrust else c.recipientForDistribution
    match toPerson with
    | .natural n => if n != t.recipientLevel then throw "Generation assignments conflict"
    | _ => throw "Prior-transfer exception needs an individual generation review"
  let today := determined ⟨kind,t.excludedAs2503e,t.previousGSTLevel.isSome,
      t.previousGSTLevel.getD 0,t.recipientLevel,t.effectsAvoidance⟩
  let r := rate t.applicableFraction
  let inc := inclusion t.applicableFraction
  match today with
  | none =>
    if b.taxPaidByTrustOnDistribution != 0 then throw "No taxable distribution to pay tax on"
    return ⟨none,none,appraise v,0,0,inc,0,0,none⟩
  | some e =>
    let tax := charge (taxable b) r
    if 100*newDistribution b > tax then
      throw "Payment exceeds this distribution's tax, review recursive gross-up separately"
    let deadline := nominalDate ⟨e,true,⟨2026,4,15⟩,⟨2025,12,31⟩⟩
    return ⟨some e,some (responsible e t.instrumentOverridesCh13),appraise v,
      taxable b,newDistribution b,inc,tax,charge (newDistribution b) r,some deadline⟩

def trustCase (terminates : Bool) : FromTrust :=
  let k := if terminates then Event.termination else Event.distribution
  let c := Occasion.mk false true .other terminates false true false true (.natural 2)
  let b := Base.mk ⟨k,200000,0,none,none⟩ (if terminates then 0 else 2000)
    (if terminates then 0 else 10000) (if terminates then 5000 else 0)
  ⟨c,false,none,2,false,b,⟨1,2⟩,false⟩

theorem trust_pays :
    ((assessTrust (trustCase false)).toOption.map (fun t => (t.dueCents,t.furtherTaxCents))) =
      some (3960000,200000) ∧
    ((assessTrust (trustCase true)).toOption.map (fun t => (t.dueCents,t.furtherTaxCents))) =
      some (3900000,0) := by decide +kernel

end TaxLaw.GST
