import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalCarBalance
import TaxLaw.CheckFederalStandard

namespace TaxLaw.CheckFederalCarDeductions
open Lean StatutoryCheck

open CheckFederalCarBalance
open CheckFederalEnergyCosts (Period calendar Money cash cents)

inductive Account where
  | payment (paidCents accruedUnpaidInterestCents : Nat)
  | accrualPointsOrDeferred (recognizedCents : Nat)
  | fee (recognizedCents : Nat) (interestForIncomeTax reportedAsInterest6050AAc : Bool)
  deriving Repr, ToJson, FromJson

def attributable : Account → Nat
  | .payment payment outstanding => min payment outstanding
  | .accrualPointsOrDeferred interest => interest
  | .fee fee interest reported => if interest && reported then fee else 0

def interestExpense : Account → Nat
  | .payment payment outstanding => payment-(payment-outstanding)
  | .accrualPointsOrDeferred interest => interest
  | .fee fee interest reported => if interest = false ∨ reported = false then 0 else fee

theorem interest_first (i : Account) : attributable i = interestExpense i := by
  cases i <;> simp [attributable,interestExpense] <;> grind

-- Distinct portions of a single taxpayer's payments or accruals,
-- using the annual method of accounting and the applicable VIN.
structure Tranche where
  loan : Loan
  recognized : California.Date
  vinIncludedOnTaxpayerReturn : Bool
  charges : List Account
  independentlyDeductedElsewhereCents : Nat
  deriving Repr, ToJson, FromJson

def active (p : Period) (t : Tranche) :=
  p.includes t.recognized && t.loan.origin.financing == .purchase && t.vinIncludedOnTaxpayerReturn

def eligibleCharges (p : Period) (t : Tranche) :=
  if active p t then portion t.loan * cents ((t.charges.map attributable).sum) else 0

def elsewhere (p : Period) (t : Tranche) :=
  if active p t then t.independentlyDeductedElsewhereCents else 0

def remainder (p : Period) (t : Tranche) := eligibleCharges p t - cents (elsewhere p t)

noncomputable def claim (p : Period) (t : Tranche) : Rat :=
  if t.recognized.stamp < p.first.stamp ∨ p.last.stamp < t.recognized.stamp ∨
    t.vinIncludedOnTaxpayerReturn = false ∨ t.loan.origin.financing ≠ .purchase then 0 else
    cents ((t.charges.map interestExpense).sum) * specified t.loan -
      cents t.independentlyDeductedElsewhereCents

theorem no_second_claim (p : Period) (t : Tranche) : remainder p t = claim p t := by
  simp only [remainder,eligibleCharges,active,Period.includes,elsewhere,claim,allocated,
    funext interest_first]
  have h : cents 0 = 0 := by decide +kernel
  grind

def invalid (p : Period) (t : Tranche) :=
  t.loan.origin.financing == .purchase && t.vinIncludedOnTaxpayerReturn &&
    (!t.recognized.valid || (p.includes t.recognized &&
      (!t.loan.valid t.recognized.stamp || remainder p t < 0)))

-- One $10,000 limit per return. The partial last $1,000 of
-- MAGI over the threshold causes a full $200 step.
def steps (joint : Bool) (magi : Int) :=
  let threshold := if joint then 20000000 else 10000000
  ((magi-threshold).toNat+99999)/100000

def blocks (joint : Bool) (magi : Int) :=
  let threshold : Int := if joint then 20000000 else 10000000
  if magi ≤ threshold then 0 else (magi-1-threshold).toNat/100000+1

theorem started_thousands (b : Bool) (n : Int) : steps b n = blocks b n := by
  cases b <;> simp [steps,blocks] <;> split <;> omega

def allowable (q : Rat) (s : Nat) : Rat :=
  max 0 (min 1000000 q - cents (20000*s))

def afterReduction (q : Rat) (s : Nat) : Rat :=
  let reduced := q - cents (20000*s)
  let cap := 1000000 - cents (20000*s)
  if reduced ≤ 0 ∨ cap ≤ 0 then 0 else if reduced ≤ cap then reduced else cap

theorem cap_before_step (q : Rat) (k : Nat) : allowable q k = afterReduction q k := by
  simp only [allowable,afterReduction]
  grind

structure Schedule where
  amountFor63 : Money
  reportElsewhereCents : Nat
  signedTaxable63 : Option Money
  deriving Repr, DecidableEq, ToJson

inductive ReturnType where
  | individual (joint : Bool) (income : CheckFederalSenior.Income) (year : Period)
  | estateOrNongrantorTrust (agi67e : Int) (year : Period)
  | linked (year : CheckFederalStandard.Return)
  | ineligible
  deriving Repr, ToJson, FromJson

def period : ReturnType → Period
  | .individual _ _ p | .estateOrNongrantorTrust _ p => p
  | .linked t => ⟨t.persons.household.firstDay,t.persons.household.lastDay⟩
  | .ineligible => calendar

def limit : ReturnType → Bool × Int
  | .individual b m _ => (b,CheckFederalSenior.modified m)
  | .linked t => (CheckFederalSenior.joint t.persons,CheckFederalSenior.modified t.income)
  | .estateOrNongrantorTrust magi _ => (false,magi)
  | .ineligible => (false,0)

def prepare (t : CheckFederalStandard.Return) :=
  {t with deductions := {t.deductions with interest163h4Cents := 0}}

def base (assessor : CheckFederalStandard.Return → CheckFederalStandard.Assessment)
    (r : ReturnType) (allowed : Rat) : Option Money :=
  match r with
  | .linked t => some (cash (((assessor (prepare t)).signedTaxableHundredths : Rat)/100 - allowed))
  | _ => none

def compute (r : ReturnType) (ts : List Tranche) : Schedule :=
  let q := (ts.map (remainder (period r))).sum
  let allowed := allowable q (steps (limit r).1 (limit r).2)
  ⟨cash allowed,(ts.map (elsewhere (period r))).sum,base CheckFederalStandard.assess r allowed⟩

noncomputable def prescribe (r : ReturnType) (ts : List Tranche) : Schedule :=
  let q := (ts.map (claim (period r))).sum
  let allowed := afterReduction q (blocks (limit r).1 (limit r).2)
  ⟨cash allowed,(ts.map (elsewhere (period r))).sum,base CheckFederalStandard.assessmentDue r allowed⟩

theorem annual (r : ReturnType) (ts : List Tranche) : compute r ts = prescribe r ts := by
  simp [compute,prescribe,funext (no_second_claim (period r)),started_thousands,
    cap_before_step,funext CheckFederalStandard.gross_and_adjusted]
def barred : ReturnType → Bool
  | .ineligible => true
  | _ => false

def ready : ReturnType → Bool
  | .linked x => CheckFederalStandard.documented x
  | _ => true

def confirm := "核对车辆与债务链、VIN 对应期间、§63 输入及另行扣抵额，已在 AGI 或其他项中使用的同笔利息须单列"

def run (r : ReturnType) (ts : List Tranche) : Outcome Schedule :=
  if barred r then .outside
  else if ready r && (period r).valid && !(ts.any (invalid (period r))) then
    .ordinary (compute r ts)
  else .needs confirm

def law (r : ReturnType) (ts : List Tranche) (y : Outcome Schedule) : Prop :=
  (barred r ∧ y = .outside) ∨
  (barred r = false ∧
    ((ready r ∧ (period r).valid ∧ (∀ t ∈ ts, invalid (period r) t = false) ∧
        y = .ordinary (prescribe r ts)) ∨
      ((ready r = false ∨ (period r).valid = false ∨ ∃ t ∈ ts, invalid (period r) t) ∧
        y = .needs confirm)))

theorem agrees (r : ReturnType) (ts : List Tranche) (y : Outcome Schedule) :
    run r ts = y ↔ law r ts y := by
  simp [run,law,annual]
  grind

def paid : Tranche :=
  ⟨current,⟨2025,9,1⟩,true,[.payment 1500000 1430000,.fee 10000 true true,
    .fee 5000 true false],200000⟩

theorem deduction_and_taxable_income :
    run (.linked CheckFederalStandard.disaster) [paid] =
      .ordinary ⟨⟨1000000,1⟩,200000,some ⟨14270000,1⟩⟩ ∧
    run (.individual false ⟨10000001,0,0,0,0⟩ calendar) [paid] =
      .ordinary ⟨⟨980000,1⟩,200000,none⟩ ∧
    run (.estateOrNongrantorTrust 10000000 calendar)
        [{paid with independentlyDeductedElsewhereCents := 360000}] =
      .ordinary ⟨⟨840000,1⟩,360000,none⟩ ∧
    run (.linked CheckFederalStandard.disaster) [{paid with vinIncludedOnTaxpayerReturn := false}] =
      .ordinary ⟨⟨0,1⟩,0,some ⟨15270000,1⟩⟩ := by decide +kernel

end TaxLaw.CheckFederalCarDeductions
