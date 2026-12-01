import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalChildClaim
import TaxLaw.UsableChildAmount
import TaxLaw.CheckFederalSenior

namespace TaxLaw.CheckFederalChildWorksheet
open Lean StatutoryCheck

open CheckFederalChildClaim
open TaxCode.Individual (Filing)

structure Payroll where
  employee3101And3201aCents : Nat
  affiliate3121lEquivalentCents : Nat
  self1401And3211aCents : Nat
  entitledRefund6413cCents : Nat
  allowed32Cents : Nat
  deriving Repr, ToJson, FromJson

structure Annual where
  agiCents : Int
  exclusion911AndHousingDeductionCents : Option Nat
  excluded931Cents : Nat
  excluded933Cents : Nat
  taxable32EarnedCents : Int
  combat112Cents : Nat
  payroll : Payroll
  taxBeforeCreditsCents : Nat
  creditLimitWorksheetA2Cents : Nat
  credits8396_8839_5695PartI_8859BeforeReservationCents : Nat
  form1040SSInsteadOf1040 : Bool
  form2555Line44Cents : Option Nat := none
  housingDeduction2555Line50Cents : Option Nat := none
  deriving Repr, ToJson, FromJson

def printedMagi (x : Annual) : Int :=
  x.agiCents + x.exclusion911AndHousingDeductionCents.getD 0 + x.excluded931Cents + x.excluded933Cents

-- §24(b)(1) describes exclusions from gross income. Schedule
-- 8812 line 2b uses the sum of Form 2555 lines 45 and 50 instead.
-- Restore netted allocable deductions (line 44) and remove the
-- §911(c)(4) housing deduction (line 50) to recover gross exclusions.
def consistent (x : Annual) :=
  let total := x.exclusion911AndHousingDeductionCents
  x.housingDeduction2555Line50Cents.getD 0 ≤ total.getD 0 &&
    (x.form2555Line44Cents.getD 0 == 0 || total.isSome)

def magi (x : Annual) : Int :=
  printedMagi x - (x.housingDeduction2555Line50Cents.getD 0 : Nat) + (x.form2555Line44Cents.getD 0 : Nat)

theorem restores_gross_exclusion (x : Annual) (gross : Nat)
    (h : gross + x.housingDeduction2555Line50Cents.getD 0 =
         x.exclusion911AndHousingDeductionCents.getD 0 + x.form2555Line44Cents.getD 0) :
    magi x = x.agiCents + gross + x.excluded931Cents + x.excluded933Cents := by
  unfold magi printedMagi
  omega

-- Carry the same gross exclusion through §§151, 163(h), 224 and
-- 225 on returns sharing the AGI and the two territorial exclusions.
def annualIncome (x : Annual) (aboveLineCents : Nat) : CheckFederalSenior.Income :=
  let net := x.exclusion911AndHousingDeductionCents.getD 0 - x.housingDeduction2555Line50Cents.getD 0
  let i : CheckFederalSenior.Income :=
    ⟨x.agiCents + aboveLineCents, aboveLineCents, 0, x.excluded931Cents, x.excluded933Cents⟩
  i.from2555 net (x.form2555Line44Cents.getD 0)

theorem annual_exclusions_agree (x : Annual) (above : Nat) (h : consistent x) :
    CheckFederalSenior.modified (annualIncome x above) = magi x := by
  simp only [consistent, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [annualIncome, CheckFederalSenior.modified, CheckFederalSenior.agi,
    CheckFederalSenior.Income.from2555, magi, printedMagi]
  omega

def reduction (joint : Bool) (m : Int) : Nat :=
  let filing := if joint then Filing.mfj else Filing.single
  (TaxCode.Individual.D.ctcReduction filing ((m+99)/100)).toNat*100

def blocks (joint : Bool) (m : Int) : Nat :=
  ((m - (if joint then 40000000 else 20000000)).toNat + 99999)/100000

theorem reduction_exact (j : Bool) (m : Int) : reduction j m = blocks j m * 5000 := by
  cases j <;> simp only [reduction, blocks, TaxCode.Individual.D.ctcReduction,
    TaxCode.Individual.D.ctcThreshold, TaxCode.Individual.D.ceilDiv,
    TaxCode.Individual.D.pos, Bool.false_eq_true, ↓reduceIte] <;> omega

-- Amounts below are in hundredths of one cent. The 15% and one-half
-- calculations remain exact even if earned or SE amounts end in .01.
def alternative (x : Payroll) :=
  (100 * (x.employee3101And3201aCents + x.affiliate3121lEquivalentCents) +
    50 * x.self1401And3211aCents) - 100 * (x.entitledRefund6413cCents + x.allowed32Cents)

def increase (x : Annual) (n : Nat) (territory : Territory) :=
  if x.exclusion911AndHousingDeductionCents.isSome then 0
  else max (15*(x.taxable32EarnedCents + x.combat112Cents - 250000).toNat)
    (if 3 ≤ n || payrollForAnyCount territory then alternative x.payroll else 0)

def creditIncrease (x : Annual) (n : Nat) (t : Territory) :=
  let earned := (x.taxable32EarnedCents + x.combat112Cents).toNat
  let p := x.payroll
  let ss := 2*(p.employee3101And3201aCents+p.affiliate3121lEquivalentCents) +
    p.self1401And3211aCents - 2*p.entitledRefund6413cCents
  let pay := if n < 3 ∧ ¬payrollForAnyCount t then 0 else (ss-2*p.allowed32Cents)*50
  if x.exclusion911AndHousingDeductionCents = none then max pay ((earned-250000)*15) else 0

theorem increase_exact (x : Annual) (n : Nat) (t : Territory) :
    increase x n t = creditIncrease x n t := by
  unfold increase creditIncrease alternative
  cases x.exclusion911AndHousingDeductionCents <;> simp
  split <;> split <;> grind

structure Amount where
  nonrefundableHundredthCent : Nat
  refundableHundredthCent : Nat
  deriving Repr, DecidableEq, ToJson

-- Reserve the nonrefundable balance per Credit Limit Worksheet B,
-- line 14. Its later credits cannot consume the reserved tax room.
def split (taxRoom later total refundable : Nat) : Amount :=
  let reserve := total - refundable
  let committed := min later (taxRoom - reserve)
  let used := min (taxRoom - committed) total
  ⟨used, min refundable (total - used)⟩

-- §24(d)(1)(B): the increase in allowed aggregate credits, measured
-- by raising the §26 limit, then the credit left for subsection (a).
def additional (taxRoom later total refundable : Nat) : Amount :=
  let claimed := min total refundable
  let refund := min (total+later) (taxRoom+claimed) - min (total+later) taxRoom
  ⟨min (total-refund) taxRoom,refund⟩

theorem increase_in_combined_credits (room later a v : Nat) :
    split room later a v = additional room later a v := by
  simp only [split,additional,Amount.mk.injEq]
  omega

structure Comparison where
  people : Count
  reducedByCents : Nat
  afterPhaseoutCents : Nat
  statute : Amount
  printed : Amount
  deriving Repr, DecidableEq, ToJson

def calculate (x : Annual) (j : Bool) (t : Territory) (s : Count) : Comparison :=
  let lose := reduction j (magi x)
  let gross := 220000*s.children
  let combined := (gross + 50000*s.other)-lose
  let wages := increase x s.children t
  let ceiling := 17000000*s.children
  let childOnly := min (100*(gross-lose)) ceiling
  let room := 100*(x.taxBeforeCreditsCents - x.creditLimitWorksheetA2Cents)
  let later := 100*x.credits8396_8839_5695PartI_8859BeforeReservationCents
  let a := split room later (combined*100) (min wages childOnly)
  let formWages := if x.form1040SSInsteadOf1040 then alternative x.payroll else wages
  let formTotal := gross+50000*s.other-reduction j (printedMagi x)
  let b := split room later (formTotal*100) (min ceiling formWages)
  ⟨s,lose,combined,a,b⟩

def entitlement (x : Annual) (j : Bool) (t : Territory) (s : Count) : Comparison :=
  let loss := blocks j (magi x) * 5000
  let total := s.other * 50000 + s.children * 220000 - loss
  let ceiling := s.children * 17000000
  let limits := min ceiling ((s.children*220000-loss)*100)
  let base := creditIncrease x s.children t
  let statutory := min limits base
  let schedule := min (if x.form1040SSInsteadOf1040 then alternative x.payroll else base) ceiling
  let room := 100*x.taxBeforeCreditsCents - 100*x.creditLimitWorksheetA2Cents
  let subsequent := 100*x.credits8396_8839_5695PartI_8859BeforeReservationCents
  ⟨s,loss,total,additional room subsequent (100*total) statutory,
    additional room subsequent (100*(s.other*50000 + s.children*220000 - blocks j (printedMagi x)*5000)) schedule⟩

theorem amounts_exact (x : Annual) (j : Bool) (t : Territory) (s : Count) :
    calculate x j t s = entitlement x j t s := by
  simp only [calculate,entitlement,reduction_exact,increase_exact,increase_in_combined_credits,
    Nat.mul_sub_left_distrib,Nat.mul_sub_right_distrib]
  simp only [Nat.add_comm,Nat.mul_comm,Nat.min_comm]

theorem neither_extra_credit_nor_double_count (taxRoom later total eligible : Nat) :
    let a := split taxRoom later total eligible
    a.nonrefundableHundredthCent + a.refundableHundredthCent ≤ total ∧
      a.nonrefundableHundredthCent ≤ taxRoom ∧ a.refundableHundredthCent ≤ eligible := by
  simp only [split]
  omega

theorem exact_step_at_one_cent :
    reduction false 20000000 = 0 ∧ reduction false 20000001 = 5000 ∧
    reduction true 40100000 = 5000 ∧ reduction true 40100001 = 10000 := by decide +kernel

theorem reserving_child_amount :
    split 22000000 12000000 22000000 17000000 = ⟨10000000,12000000⟩ := by decide +kernel

end TaxLaw.CheckFederalChildWorksheet
