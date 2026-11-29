import TaxLaw.Recertification
namespace TaxLaw.FilingCredit
open Lean
open TaxCode.Individual
-- §32(c)(2). Each component must occur once. SE amounts are net
-- earnings under §1402(a), determined WITH the §164(f) deduction.
-- A community share of the other earner's compensation is not this
-- person's earned income. Divide §407(d)(4)/(7) assignments only
-- to the extent of actual IV-A state subsidy.
inductive Receipt where
  | taxableEmployee (payment eligibleWorkfareSubsidy : Nat) (subjectToCAWithholding : Bool)
  | adjustedSelfEmployment (amount : Int)
  | pensionOrAnnuity (amount : Nat)
  | section871a (amount : Nat)
  | servicesAsInmate (amount : Nat)
  | communityShareOnly (amount : Int)
  deriving ToJson, FromJson, Repr

def taxablePay (state : Bool) : Receipt → Int
  | .taxableEmployee n sub withheld => if state && !withheld then 0 else ↑(n-sub)
  | .adjustedSelfEmployment n => n
  | _ => 0

theorem excluded_categories (state : Bool) (n : Nat) (m : Int) :
    taxablePay state (.pensionOrAnnuity n) = 0 ∧ taxablePay state (.section871a n) = 0 ∧
    taxablePay state (.servicesAsInmate n) = 0 ∧ taxablePay state (.communityShareOnly m) = 0 ∧
    taxablePay state (.adjustedSelfEmployment m) = m := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem subsidy_and_withholding (gross sub : Nat) (ok : sub ≤ gross) (withheld : Bool) :
    taxablePay false (.taxableEmployee gross sub withheld) = (gross:Int)-sub ∧
    taxablePay true (.taxableEmployee gross sub withheld) =
      (if withheld then (gross:Int)-sub else 0) := by
  cases withheld <;> simp [taxablePay] <;> omega

-- §32(i)(2). The passive list is net by §469 activity and must
-- EXCLUDE both earned income and items already captured in A–D.
structure InvestmentIncome where
  includibleInterestDividends : Nat
  exemptInterest : Nat
  nontradeRentsRoyalties : Nat
  directlyAllocatedExpensesExInterest : Nat
  properlyAllocatedInterest : Nat
  signedGainNet1222 : Int
  disjointPassive469 : List Int
  deriving ToJson, FromJson, Repr

def netOther (i : InvestmentIncome) :=
  i.nontradeRentsRoyalties - (i.directlyAllocatedExpensesExInterest+i.properlyAllocatedInterest) +
    i.disjointPassive469.sum.toNat

def disqualifying (i : InvestmentIncome) :=
  i.includibleInterestDividends + i.exemptInterest + i.signedGainNet1222.toNat + netOther i

theorem investment_buckets (i : InvestmentIncome) :
    (disqualifying i : Int) = i.includibleInterestDividends + (i.exemptInterest : Int) +
      max 0 ((i.nontradeRentsRoyalties:Int)-i.directlyAllocatedExpensesExInterest-i.properlyAllocatedInterest) +
      max 0 i.signedGainNet1222 + max 0 i.disjointPassive469.sum := by
  unfold disqualifying netOther; omega

theorem no_offset (i : InvestmentIncome) :
    i.includibleInterestDividends+i.exemptInterest ≤ disqualifying i := by
  unfold disqualifying; omega

-- This query starts AFTER the federal and state eligibility tests.
-- The CA form's separate worksheet for 8814 and 4797 is input
-- independently. The caller may not use §32(i) as that worksheet.
structure EarnedInputs where
  receipts : List Receipt
  excluded : List ExcludedPay
  investments : InvestmentIncome
  form3514WorksheetInvestments : Nat
  agi : Int
  joint : Bool
  federalCount : Nat
  stateCount : Nat
  confirmedOrderEligibilityAndDisjointUSAndCAFacts : Bool
  deriving ToJson, FromJson, Repr

structure Amounts where
  earned32 : Int
  earned8812 : Int
  earned3514 : Int
  investmentExcess32 : Nat
  investmentExcess3514 : Nat
  refundable32 : Int
  unprorated3514 : Int
  deriving Repr, ToJson, DecidableEq

def postEligibility (x : EarnedInputs) : Amounts :=
  let us := (x.receipts.map (taxablePay false)).sum
  let ca := (x.receipts.map (taxablePay true)).sum
  let e := us + (x.excluded.map ExcludedPay.eic).sum
  let w := ca + (x.excluded.map ExcludedPay.ca).sum
  let over := disqualifying x.investments-D.eicInvestmentLimit.toNat
  let overCA := x.form3514WorksheetInvestments-4814
  ⟨e,us+(x.excluded.map ExcludedPay.actc).sum,w,over,overCA,
    if over > 0 then 0 else D.eicWorksheet x.federalCount x.joint e x.agi,
    if overCA > 0 then 0 else California.calEITC w x.agi x.stateCount⟩

def amounts (x : EarnedInputs) : Except String Amounts := do
  if !x.confirmedOrderEligibilityAndDisjointUSAndCAFacts ||
       x.excluded.length > (if x.joint then 2 else 1) ||
       x.receipts.any (fun r => match r with | .taxableEmployee n s _ => s > n | _ => false) then
    throw "Determine eligibility, subsidy, nonoverlap, and state investment worksheet. One election per earner"
  return postEligibility x

theorem controls32 (x : EarnedInputs) :
    let r := postEligibility x
    (disqualifying x.investments > 11950 → r.refundable32 = 0) ∧
      (disqualifying x.investments ≤ 11950 →
       some r.refundable32 = worksheetA x.federalCount x.joint r.earned32 x.agi) := by
  have a : D.eicInvestmentLimit.toNat = 11950 := rfl
  simp only [public_worksheet]
  dsimp only [postEligibility]
  rw [a]
  split <;> grind

theorem controls3514 (x : EarnedInputs) :
    let r := postEligibility x
    (x.form3514WorksheetInvestments > 4814 → r.unprorated3514 = 0) ∧
      (x.form3514WorksheetInvestments ≤ 4814 →
       r.unprorated3514 = California.calEITC r.earned3514 x.agi x.stateCount) := by
  simp only [postEligibility]
  grind

def passiveClaim (exempt : Nat) : EarnedInputs :=
  ⟨[.taxableEmployee 8200 200 true,.pensionOrAnnuity 1000,.servicesAsInmate 500,
     .adjustedSelfEmployment 2000],[],
    ⟨0,exempt,1750,1500,500,-300,[100,-180]⟩,exempt,11400,false,1,1,true⟩
end TaxLaw.FilingCredit
