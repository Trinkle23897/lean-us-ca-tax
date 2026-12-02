import TaxLaw.CheckFederalStandard
import TaxLaw.RateBasis
import TaxLaw.CheckFederalMarriage
import TaxLaw.CheckFederalSale

namespace TaxLaw.ReviewedAssetsFamily

open StatutoryCheck

namespace Marriage
open CheckFederalMarriage

def measured (x : Household) :=
  let d := x.spouseDeath.getD x.lastDay
  if d.stamp < x.firstDay.stamp ∨ x.lastDay.stamp < d.stamp then x.lastDay else d

def childTest (x : Household) (c : Child) : Bool :=
  match c.relation, c.dependentClass with
  | .other, _ | _, .neither => false
  | _, _ => decide (c.days x.firstDay x.lastDay / 2 < c.sharedPrincipalHomeDays)

def independentHome (x : Household) : Bool :=
  let allCosts := x.costsPaidByTaxpayerCents + x.costsPaidByOthersCents
  decide (x.spouseMemberDaysInLastSixMonths = 0 ∧ allCosts / 2 < x.costsPaidByTaxpayerCents) &&
    x.maintainedAsTaxpayerHome && x.separateReturn && x.children.any (childTest x)

/-- Two statuses for the same verified union. The caller's legal provision
    determines which subsection it invokes. The date validator is shared. -/
def predict (x : Household) : Outcome Status :=
  if datesOK x then
    match x.unionAtMeasurement with
    | .finalDivorce | .separateMaintenance | .noMarriage => .ordinary ⟨measured x, false, false⟩
    | .marriage =>
      if independentHome x then .special ⟨measured x, true, false⟩
      else .ordinary ⟨measured x, true, true⟩
  else .needs missing

theorem date_of_measurement (x : Household) : day x = measured x := by
  cases h : x.spouseDeath <;> simp [day, measured, h]
  grind

theorem same_child_for_both_tests (x : Household) (c : Child) :
    childTest x c = true ↔ Child.admitted x.firstDay x.lastDay c = true := by
  have half : c.days x.firstDay x.lastDay / 2 < c.sharedPrincipalHomeDays ↔
      2 * c.sharedPrincipalHomeDays > c.days x.firstDay x.lastDay := by omega
  cases h : c.relation <;> cases t : c.dependentClass <;>
    simp [Child.admitted, childTest, h, t, half]

theorem household_conditions (x : Household) :
    independentHome x = true ↔ livedApart x = true := by
  rw [apart_exact]
  have half : (x.costsPaidByTaxpayerCents + x.costsPaidByOthersCents) / 2 <
      x.costsPaidByTaxpayerCents ↔ x.costsPaidByOthersCents < x.costsPaidByTaxpayerCents := by omega
  simp only [independentHome, Bool.and_eq_true, decide_eq_true_eq, half, List.any_eq_true,
    same_child_for_both_tests, child_exact, conditionsB]
  grind

theorem proved (x : Household) : marriage.run x = predict x := by
  change run x = predict x
  simp only [run, predict, Bool.and_eq_true, beq_iff_eq, date_of_measurement, household_conditions]
  cases h : datesOK x <;> cases x.unionAtMeasurement <;> simp

end Marriage

namespace Sale
open CheckFederalSale

def price (p : Proceeds) : Int :=
  let debt := (p.liabilitiesRelievedCents : Int) - p.acquisitionDebtOutsideBasisCents -
    p.separateRecourseDischargeCents
  let tax := (p.buyerPaidSeller164dTaxCents : Int) - p.reimbursedBuyer164dTaxCents +
    p.portionPaidAndCapitalized266InEarlierYearCents
  (p.cashCents : Int) - p.sellingCostsCents + p.noncashValueCents + tax + debt

def start (o : Origin) : Basis :=
  match o with
  | .statutory b => b
  | .cost paid own seller =>
    let cost := paid + seller - own
    ⟨cost, cost⟩

def omitted (t : Title) : Basis :=
  match t.interest, t.allInterestsTransferredInTransaction with
  | .other, _ | _, true => ⟨0, 0⟩
  | _, false => t.adjustedPortionFromWhole1014or1015or1041

def account (t : Title) (side : Basis → Nat) : Nat :=
  ((side (start t.initial) : Int) - side (omitted t) +
    side t.increases1016 - side t.decreases1016).toNat

/-- §1011(b) apportions the gain basis. A postponed deduction or a
    carryover can cause apportionment in the year of the sale. -/
def units (p : Option PartGift) (value : Int) : Nat × Nat :=
  match p with
  | none => (1, 1)
  | some g =>
    if 0 < max g.deductible170NowCents (max g.carryover170Cents g.postponed170a3Cents) then
      (value.toNat, g.wholeFairValueCents)
    else (1, 1)

def thisYear (how : Recognition) (gain loss scale : Nat) : Option Fraction :=
  match how with
  | .otherDisposition => none
  | .full => some ⟨(gain : Int) - loss, scale⟩
  | .nonrecognition dg dl =>
    let keepGain := ((gain : Int) - (dg * scale : Nat)).toNat
    let keepLoss := ((loss : Int) - (dl * scale : Nat)).toNat
    some ⟨(keepGain : Int) - keepLoss, scale⟩
  | .installment contract principal recapture atSale =>
    let immediate := if atSale then recapture * scale else 0
    let balance := gain - recapture * scale
    some ⟨(balance * principal + immediate * contract : Nat), contract * scale⟩

def worksheet (x : Transaction) : Result :=
  let amount := price x.price
  let (sold, scale) := units x.giftPart amount
  let forGain := sold * account x.title Basis.gain
  let forLoss := account x.title Basis.loss
  let gain := (amount * scale - forGain).toNat
  let loss := match x.giftPart with
    | some _ => 0
    | none => ((forLoss : Int) - amount).toNat
  ⟨amount, forGain, forLoss, scale, gain, loss, thisYear x.recognition gain loss scale⟩

/-- Reuse the input consistency checks. Eligibility for a special recognition
    regime and the source of each basis portion are external legal questions. -/
def predict : Facts → Outcome Result
  | .continuingOwnership => .outside
  | .disposition x => if supported x then .ordinary (worksheet x) else .needs missing

theorem receipt_components (q : Proceeds) (h : proceedsOK q) : realized q = price q := by
  rw [net_receipts q h]
  simp only [price, consideration]
  omega

theorem origin_components (o : Origin) (h : originOK o) : purchase o = start o := by
  cases o <;> simp_all [originOK, purchase, start]
  omega

theorem gain_and_loss_accounts (t : Title) (h : originOK t.initial) :
    adjusted t = ⟨account t Basis.gain, account t Basis.loss⟩ := by
  simp only [account, ← origin_components t.initial h, adjusted]
  cases a : t.interest <;> cases b : t.allInterestsTransferredInTransaction <;>
    simp [omitted, a, b] <;> omega

theorem immediate_or_later_gift (p : Option PartGift) (v : Int) :
    units p v = (share p v, denominator p) := by
  rw [charitable_fraction]
  cases p <;> simp [allocation, units]
  grind

theorem deferred_balance (r : Recognition) (g l d : Nat) :
    recognition r g l d = thisYear r g l d := by
  cases r with
  | full | otherDisposition => rfl
  | nonrecognition a b => simp [recognition, thisYear]; omega
  | installment a b c y => cases y <;> simp [recognition, thisYear, Nat.mul_comm, Nat.add_comm]

theorem independent_worksheet (x : Transaction) (valid : supported x) :
    compute x = worksheet x := by
  have purchaseOK : originOK x.title.initial := by
    simp only [supported, Bool.and_eq_true] at valid
    grind
  have receiptOK : proceedsOK x.price := by
    simp only [supported, Bool.and_eq_true] at valid
    grind
  simp only [worksheet, compute, gain_and_loss_accounts x.title purchaseOK,
    receipt_components x.price receiptOK, immediate_or_later_gift, deferred_balance]
  rw [Nat.mul_comm (account x.title Basis.gain)]
  cases p : x.giftPart <;> simp [denominator]

theorem proved (x : Facts) : sale.run x = predict x := by
  change run x = predict x
  cases x with
  | continuingOwnership => rfl
  | disposition t =>
    by_cases valid : supported t
    · simp [run, predict, valid, independent_worksheet t valid]
    · simp [run, predict, valid]

end Sale
end TaxLaw.ReviewedAssetsFamily

namespace TaxLaw.MarriageBoundaries
open CheckFederalMarriage

/-- The other parent belonged to this household from January 1 to June 30,
    then moved out permanently. Both parents are still legally married. -/
def june : Household :=
  ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,none,.marriage,true,true,1800000,1200000,0,
   [⟨.byBirth,.qualifyingChild,365,none,none⟩]⟩

def formerResidenceTest (janToJune : Nat) (x : Household) : Bool :=
  janToJune + x.spouseMemberDaysInLastSixMonths == 0

theorem part_year_separation :
    formerResidenceTest 181 june = false ∧
    marriage.run june = .special ⟨⟨2025,12,31⟩,true,false⟩ ∧
    marriage.run {june with spouseMemberDaysInLastSixMonths := 1} =
      .ordinary ⟨⟨2025,12,31⟩,true,true⟩ := by
  exact ⟨rfl, rfl, rfl⟩

/-- Both the home and dependency tests must hold for the same child. -/
theorem children_evaluated_individually :
    let dependent := Child.mk .step .qualifyingRelative 182 none none
    let resident := Child.mk .step .neither 365 none none
    marriage.run {june with children := [resident,dependent]} =
      .ordinary ⟨⟨2025,12,31⟩,true,true⟩ ∧
    marriage.run {june with children := [resident,{dependent with sharedPrincipalHomeDays := 183}]} =
      .special ⟨⟨2025,12,31⟩,true,false⟩ := by
  exact ⟨rfl, rfl⟩

/-- Assume all remaining §2 tests and the basic standard deduction.
    Form 1040 line 16, whole dollars, all income ordinary. -/
def ordinaryTax (married : Bool) : Int :=
  let status : TaxCode.Individual.Filing := if married then .mfs else .hoh
  let taxable := 140000 - CheckFederalStandard.baseCents status / 100
  (Taxable.rateReadings status ⟨taxable, 0, 0, 0, 0, 0⟩).2.1

def parentsTax (requireWholeYear : Bool) : Option Int :=
  match marriage.run june with
  | .special status =>
    let married := if requireWholeYear && !formerResidenceTest 181 june then
      status.marriedUnderA else status.marriedWhenBInvoked
    some (ordinaryTax married)
  | _ => none

theorem annual_test_changes_income_tax :
    parentsTax false = some 19038 ∧ parentsTax true = some 22667 ∧
    (parentsTax true).getD 0 - (parentsTax false).getD 0 = 3629 := by decide +kernel

end TaxLaw.MarriageBoundaries
