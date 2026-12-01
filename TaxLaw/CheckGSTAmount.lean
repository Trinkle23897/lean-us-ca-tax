import TaxLaw.CheckGSTEvent

namespace TaxLaw.CheckGSTAmount
open Lean StatutoryCheck CheckGSTEvent
open GST (Event Obligation Fraction)

/-- One separable portion, after the rules on simultaneous terminations,
    effective dates, mixed trusts and prior transfers have been applied. -/
structure Prior where
  earlierTransfereeLevel : Int
  transfereeLevelNow : Int
  anyGSTAvoided : Bool
  deriving Repr, ToJson, FromJson

inductive Payment where
  | directTuition170b1Aii
  | directMedical213dUnreimbursed
  | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure Estate where
  chapter11Value : Nat
  otherFixedCharges : Nat
  exemptionAllocated : Nat
  deriving Repr, ToJson, FromJson

/-- A direction assigning a fixed portion of this very tax, distinct
    from two separately valued interests with different tax burdens. -/
structure Shared where
  borneByTransferredProperty : Nat
  denominator : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Valuation where
  | atTransfer
  | includedInGrossEstate (property : Estate)
  | simultaneousDeathTermination (allAffectedPropertyUnder2032 : Nat)
  deriving Repr, ToJson, FromJson

structure Facts where
  day : California.Date
  occasion : OccasionFacts
  exemptUnder1986Transition : Bool
  payment : Payment
  priorGSTOnThisPortion : Option Prior
  simultaneousAndResultOfDeath : Bool
  instrumentSpecificallyReallocatesGST : Bool
  partialBurden : Option Shared
  valueAtTransfer : Nat
  valuation : Valuation
  consideration : Nat
  transfereeGSTExpenses : Nat
  propertyDeductionsLike2053 : Nat
  fraction : Fraction
  /-- All tax, penalties and interest actually paid by the source trust
      on the recipient's behalf, segregated from the original payment. -/
  taxPenaltiesInterestPaidByTrust : Nat
  expensesAssignedToAdditionalDistribution : Nat
  yearEndFraction : Option Fraction
  deriving Repr, ToJson, FromJson

def priorExclusion (p : Prior) :=
  p.earlierTransfereeLevel ≥ p.transfereeLevelNow && !p.anyGSTAvoided

def excluded (x : Facts) :=
  x.exemptUnder1986Transition || x.payment != .other || x.priorGSTOnThisPortion.any priorExclusion

def Excluded (x : Facts) : Prop :=
  (∃ p, x.priorGSTOnThisPortion = some p ∧ ¬p.anyGSTAvoided ∧
    p.transfereeLevelNow ≤ p.earlierTransfereeLevel) ∨
  x.exemptUnder1986Transition ∨ x.payment = .directTuition170b1Aii ∨
    x.payment = .directMedical213dUnreimbursed

theorem previously_taxed (x : Facts) : excluded x = true ↔ Excluded x := by
  cases h : x.priorGSTOnThisPortion <;> cases g : x.payment <;>
    simp [excluded, Excluded, priorExclusion, h, g] <;> grind

def validInput (x : Facts) :=
  let f := x.occasion
  x.day.valid && x.day.year == 2025 && partyValid f.directRecipient &&
    partyValid f.distributee && valid f.futureSkip &&
    (!f.descendantDiesAndThisPortionPassesToSkipPersons ||
      (f.interestEnds && f.fromTrust && x.simultaneousAndResultOfDeath))

def consistent (x : Facts) (k : Event) : Bool :=
  let valuationOK := match x.valuation with
    | .atTransfer => !(GST.isDirect k && x.simultaneousAndResultOfDeath)
    | .includedInGrossEstate a => GST.isDirect k && x.simultaneousAndResultOfDeath &&
        a.exemptionAllocated ≤ a.chapter11Value - x.consideration - a.otherFixedCharges
    | .simultaneousDeathTermination _ => k == .termination && x.simultaneousAndResultOfDeath
  let toPerson := if GST.isDirect k then x.occasion.directRecipient else x.occasion.distributee
  let levelOK := x.priorGSTOnThisPortion.all fun p => match toPerson with
    | .individual n => n == p.transfereeLevelNow
    | _ => true
  let allocationOK := x.partialBurden.all fun b =>
    GST.isDirect k && x.simultaneousAndResultOfDeath &&
      x.instrumentSpecificallyReallocatesGST &&
      0 < b.borneByTransferredProperty && b.borneByTransferredProperty < b.denominator
  valuationOK && levelOK && allocationOK &&
    (k == .distribution || (x.transfereeGSTExpenses == 0 && x.taxPenaltiesInterestPaidByTrust == 0)) &&
    (k == .termination || x.propertyDeductionsLike2053 == 0) &&
    (if x.taxPenaltiesInterestPaidByTrust == 0 then x.expensesAssignedToAdditionalDistribution == 0
     else !excluded x && x.yearEndFraction.isSome)

def base (x : Facts) (k : Event) : GST.Base :=
  let estate := match x.valuation with | .includedInGrossEstate a => some a.chapter11Value | _ => none
  let alternate := match x.valuation with | .simultaneousDeathTermination n => some n | _ => none
  ⟨⟨k,x.valueAtTransfer,x.consideration,estate,alternate⟩,x.transfereeGSTExpenses,
    x.taxPenaltiesInterestPaidByTrust,x.propertyDeductionsLike2053⟩

def net (x : Facts) :=
  let gross := match x.valuation with
    | .atTransfer => x.valueAtTransfer
    | .includedInGrossEstate a => a.chapter11Value
    | .simultaneousDeathTermination n => n
  gross - x.consideration

def deductible (x : Facts) : Event → Nat
  | .distribution => x.transfereeGSTExpenses
  | .termination => x.propertyDeductionsLike2053
  | _ => 0

theorem value_after_price (x : Facts) (k : Event) (ok : consistent x k = true) :
    GST.appraise (base x k).property = net x ∧ GST.taxable (base x k) = net x - deductible x k := by
  cases k <;> cases v : x.valuation <;>
    simp [v, consistent, GST.isDirect, GST.taxable, GST.appraise, GST.electedValue,
      base, net, deductible] at *

structure Addition where
  deemedDate : California.Date
  distributedDollars : Nat
  taxableDollars : Nat
  rateMillionths : Nat
  taxCents : Nat
  deriving Repr, ToJson, DecidableEq

def additional (x : Facts) : Option Addition := do
  let n := x.taxPenaltiesInterestPaidByTrust
  guard (n > 0)
  let ratio ← x.yearEndFraction
  let subject := n - x.expensesAssignedToAdditionalDistribution
  return ⟨⟨x.day.year,12,31⟩,n,subject,GST.rate ratio,GST.charge subject (GST.rate ratio)⟩

theorem trust_payment (x : Facts) (r : Fraction) (day : x.day.year = 2025)
    (pos : 0 < x.taxPenaltiesInterestPaidByTrust) (h : x.yearEndFraction = some r) :
    let subject := x.taxPenaltiesInterestPaidByTrust - x.expensesAssignedToAdditionalDistribution
    additional x = some ⟨⟨2025,12,31⟩,x.taxPenaltiesInterestPaidByTrust,subject,
      400*GST.inclusion r, GST.charge subject (400*GST.inclusion r)⟩ := by
  simp [additional, guard, day, h, pos, GST.rate]

structure Liability where
  event : Event
  personAndProperty : Obligation
  estateTaxProcedure : Bool
  netValue : Nat
  taxableDollars : Nat
  rateMillionths : Nat
  taxCents : Nat
  yearEndDistribution : Option Addition
  deriving Repr, ToJson, DecidableEq

def bill (x : Facts) (k : Event) : Liability :=
  let b := base x k
  let r := GST.rate x.fraction
  ⟨k,GST.responsible k x.instrumentSpecificallyReallocatesGST,x.simultaneousAndResultOfDeath,
    GST.appraise b.property,GST.taxable b,r,GST.charge (GST.taxable b) r,additional x⟩

def Tax (x : Facts) (k : Event) (v : Liability) : Prop :=
  let liable := if k = .distribution then GST.Payer.recipient
    else if k = .directOther then .transferor else .trustee
  v.event = k ∧ v.personAndProperty = ⟨liable,!x.instrumentSpecificallyReallocatesGST,true⟩ ∧
  v.estateTaxProcedure = x.simultaneousAndResultOfDeath ∧
  v.netValue = net x ∧ v.taxableDollars = v.netValue - deductible x k ∧
  v.rateMillionths = 400 * GST.inclusion x.fraction ∧
  v.taxCents = (100 * v.taxableDollars * v.rateMillionths + 500000) / 1000000 ∧
  v.yearEndDistribution = additional x

theorem imposed_amount_and_payer (x : Facts) (k : Event) (ok : consistent x k = true) (v) :
    bill x k = v ↔ Tax x k v := by
  obtain ⟨a,b⟩ := value_after_price x k ok
  cases v
  simp only [bill, Tax, GST.responsible, GST.rate, GST.charge, California.ppm, a, b]
  cases k <;> simp [GST.payer] <;> grind

/-- Form 706 Schedule R: if this property bears its own GST, solve
    tax = 40% × (line 8 − tax). Part III uses 40% of line 8 itself.
    Work to the nearest cent. Other estate charges are already allocated. -/
def estateCharge (allocatedElsewhere : Bool) (line8 : Nat) : Nat :=
  if allocatedElsewhere then 40 * line8 else (200 * line8 + 3) / 7

def DirectTax (allocatedElsewhere : Bool) (line8 cents : Nat) : Prop :=
  (allocatedElsewhere ∧ cents = 40 * line8) ∨
  (¬allocatedElsewhere ∧ 200 * line8 ≤ 7 * cents + 3 ∧ 7 * cents ≤ 200 * line8 + 3)

theorem tax_charged_to_itself (b : Bool) (d c : Nat) :
    estateCharge b d = c ↔ DirectTax b d c := by
  cases b <;> simp [estateCharge, DirectTax] <;> omega

/-- Conditional on a *single* transfer bearing n/q of its own tax,
    T = 0.4 (B - nT/q). Schedule R prints the two endpoints. A mixed
    direction calls for review of the instrument, allocation and form. -/
def sharedEstimate (b : Shared) (dollars : Nat) :=
  let factor := 5*b.denominator + 2*b.borneByTransferredProperty
  (400*dollars*b.denominator + factor) / (2*factor)

theorem partial_charge_nearest (b : Shared) (q : 0 < b.denominator) (d c : Nat) :
    let k := 5*b.denominator + 2*b.borneByTransferredProperty
    sharedEstimate b d = c ↔
      c*(2*k) ≤ 400*d*b.denominator + k ∧ 400*d*b.denominator + k < (c+1)*(2*k) := by
  have bounds (a n : Nat) (h : 0 < n) :
      a / n = c ↔ c*n ≤ a ∧ a < (c+1)*n := by
    rw [← Nat.le_div_iff_mul_le h, ← Nat.div_lt_iff_lt_mul h]
    omega
  apply bounds
  omega

inductive Focus where
  | all | distribution | termination | skip

def applies : Focus → Event → Bool
  | .all, _ => true
  | .distribution, k => k == .distribution
  | .termination, k => k == .termination
  | .skip, k => GST.isDirect k

inductive Effect where
  | excluded (potentialEvent : Event)
  | due (tax : Liability)
  | deathSkip (event : Event) (who : Obligation) (afterChargesAndExemption : Nat) (taxCents : Nat)
  | mixedBurdenNeedsReview (event : Event) (payer : GST.Payer) (share : Shared)
      (afterChargesAndExemption : Nat) (conditionalCents : Nat)
  deriving Repr, DecidableEq, ToJson

def directAmount (x : Facts) : Option Nat :=
  match x.valuation with
  | .includedInGrossEstate a => some (net x - a.otherFixedCharges - a.exemptionAllocated)
  | _ => none

def compute (x : Facts) (k : Event) : Outcome Effect :=
  match directAmount x with
  | none => .ordinary (.due (bill x k))
  | some d =>
    match x.partialBurden with
    | none => .special (.deathSkip k (GST.responsible k x.instrumentSpecificallyReallocatesGST)
        d (estateCharge x.instrumentSpecificallyReallocatesGST d))
    | some b => .special (.mixedBurdenNeedsReview k (GST.payer k) b d (sharedEstimate b d))

def Imposed (x : Facts) (k : Event) (y : Outcome Effect) : Prop :=
  (directAmount x = none ∧ ∃ v, Tax x k v ∧ y = .ordinary (.due v)) ∨
  (x.partialBurden = none ∧ ∃ d c, directAmount x = some d ∧
    DirectTax x.instrumentSpecificallyReallocatesGST d c ∧
    y = .special (.deathSkip k (GST.responsible k x.instrumentSpecificallyReallocatesGST) d c)) ∨
  (∃ d b, directAmount x = some d ∧ x.partialBurden = some b ∧
    y = .special (.mixedBurdenNeedsReview k (GST.payer k) b d (sharedEstimate b d)))

theorem charged (x : Facts) (k : Event) (ok : consistent x k = true) (y) :
    compute x k = y ↔ Imposed x k y := by
  cases h : directAmount x <;> cases g : x.partialBurden <;>
    simp [compute, Imposed, h, g, ← tax_charged_to_itself, ← imposed_amount_and_payer x k ok] <;> grind

def missing : Outcome Effect := .needs
  "Check the 2025 event, actuarial probability, prior generation, valuation election, GST burden, expenses or December 31 ratio."

def determine (q : Focus) (x : Facts) (k : Event) : Outcome Effect :=
  if !applies q k then .outside
  else if !consistent x k then missing
  else if excluded x then .special (.excluded k)
  else compute x k

def Conclusion (q : Focus) (x : Facts) (k : Event) (y : Outcome Effect) : Prop :=
  (¬applies q k ∧ y = .outside) ∨
  (applies q k ∧ ((¬consistent x k ∧ y = missing) ∨
    (consistent x k ∧ ((Excluded x ∧ y = .special (.excluded k)) ∨
      (¬Excluded x ∧ Imposed x k y)))))

theorem branches (q : Focus) (x : Facts) (k : Event) (y) :
    determine q x k = y ↔ Conclusion q x k y := by
  cases h : consistent x k
  · simp [determine, Conclusion, h]; grind
  · simp [determine, Conclusion, h, ← previously_taxed, ← charged x k h]
    grind

def run (q : Focus) (x : Facts) : Outcome Effect :=
  if !validInput x then missing
  else match GST.event (occasion x.occasion) with
    | none => .outside
    | some k => determine q x k

def Law (q : Focus) (x : Facts) (y : Outcome Effect) : Prop :=
  (¬validInput x ∧ y = missing) ∨
  (validInput x ∧ ((Occurs x.occasion none ∧ y = .outside) ∨
    (∃ k, Occurs x.occasion (some k) ∧ Conclusion q x k y)))

theorem assessed (q : Focus) (x : Facts) (y) : run q x = y ↔ Law q x y := by
  cases h : GST.event (occasion x.occasion) <;>
    simp [run, Law, h, ← event_priority, ← branches] <;> grind

def distributed : Facts :=
  ⟨⟨2025,3,15⟩,⟨false,true,.other,false,false,.permitted,false,true,.individual 2⟩,
    false,.other,none,false,false,none,200000,.atTransfer,0,2000,0,⟨1,2⟩,10000,100,some ⟨1,4⟩⟩

def sample : Focus → Facts
  | .all | .distribution => distributed
  | .termination => { distributed with
      occasion := {distributed.occasion with interestEnds := true},
      simultaneousAndResultOfDeath := true, valuation := .simultaneousDeathTermination 180000,
      transfereeGSTExpenses := 0, propertyDeductionsLike2053 := 5000,
      taxPenaltiesInterestPaidByTrust := 0, expensesAssignedToAdditionalDistribution := 0,
      yearEndFraction := none }
  | .skip => { distributed with
      occasion := ⟨true,false,.individual 2,false,false,.barred,false,false,.other⟩,
      simultaneousAndResultOfDeath := true, valuation := .includedInGrossEstate ⟨200000,10000,50000⟩,
      transfereeGSTExpenses := 0, taxPenaltiesInterestPaidByTrust := 0,
      expensesAssignedToAdditionalDistribution := 0, yearEndFraction := none }

def transfers (q : Focus) := rule (Law q) (run q) (assessed q) (sample q)

theorem two_dates_two_rates :
    run .all distributed = .ordinary (.due
      ⟨.distribution,⟨.recipient,true,true⟩,false,200000,198000,200000,3960000,
        some ⟨⟨2025,12,31⟩,10000,9900,300000,297000⟩⟩) ∧
    run .distribution {distributed with yearEndFraction := none} = missing ∧
    run .termination distributed = .outside := by decide +kernel

theorem direct_skip_uses_actual_burden :
    run .all (sample .skip) = .special (.deathSkip .directOther ⟨.transferor,true,true⟩ 140000 4000000) ∧
    run .all {(sample .skip) with instrumentSpecificallyReallocatesGST := true} =
      .special (.deathSkip .directOther ⟨.transferor,false,true⟩ 140000 5600000) ∧
    run .all {(sample .skip) with instrumentSpecificallyReallocatesGST := true, partialBurden := some ⟨1,2⟩} =
      .special (.mixedBurdenNeedsReview .directOther .transferor ⟨1,2⟩ 140000 4666667) := by decide +kernel

end TaxLaw.CheckGSTAmount
