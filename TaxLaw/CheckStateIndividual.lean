import TaxLaw.CheckFederalStatus
import TaxLaw.CheckStateIncome

namespace TaxLaw.CheckStateIndividual
open StatutoryCheck Lean California
open CheckFederalStatus (underA underB partI)

inductive Classification where
  | household (head unmarriedForPartI : Bool)
  | survivingSpouse (qualifies : Bool)
  deriving Repr, DecidableEq, ToJson

/-- Form 3532 includes a citizenship or residence test. Under §2(b)
    the corresponding disqualification concerns a married child. Check
    whether another qualifying person suffices before reporting the issue. -/
def disputed (x : CheckFederalStatus.Facts) :=
  CheckFederalStatus.head x &&
    !(x.parents.any (CheckFederalStatus.supports x.household)) &&
    !((CheckFederalStatus.pairs x).any fun m =>
      CheckFederalSurvivor.headWith x.household m && !m.2.failsJointOrCitizenshipTest)

def needs3532 : Outcome Classification := .needs
  "按 §2(b) 可报户主。加州申报取决于未婚子女是否须满足 2025 年 FTB 3532 所列的公民或居民测试，须核实州法依据。"

def classify (widow : Bool) (x : CheckFederalStatus.Facts) : Outcome Classification :=
  if !CheckFederalStatus.valid x then .needs CheckFederalStatus.missing
  else if widow then .ordinary (.survivingSpouse (CheckFederalStatus.survivor x))
  else if disputed x then needs3532
  else .ordinary (.household (CheckFederalStatus.head x) (CheckFederalStatus.unmarried x))

def ClassificationLaw (widow : Bool) (x : CheckFederalStatus.Facts) (v : Outcome Classification) : Prop :=
  (¬CheckFederalStatus.valid x ∧ v = .needs CheckFederalStatus.missing) ∨
  (CheckFederalStatus.valid x ∧
    ((widow ∧ ∃ a : Bool, (a ↔ underA x) ∧ v = .ordinary (.survivingSpouse a)) ∨
     (¬widow ∧ disputed x ∧ v = needs3532) ∨
     (¬widow ∧ ¬disputed x ∧ ∃ b c : Bool, (b ↔ underB x) ∧ (c ↔ partI x) ∧ v = .ordinary (.household b c))))

theorem only_incorporated_definitions (w : Bool) (x : CheckFederalStatus.Facts) (v) :
    classify w x = v ↔ ClassificationLaw w x v := by
  simp only [ClassificationLaw, ← CheckFederalStatus.two_year_status, ← CheckFederalStatus.household_status,
    ← CheckFederalStatus.unmarried_exact, ← Bool.eq_iff_iff, exists_eq_left]
  cases w <;> simp [classify] <;> grind

def status (widow : Bool) :=
  rule (ClassificationLaw widow) (classify widow) (only_incorporated_definitions widow)
    (if widow then CheckFederalStatus.widowed else CheckFederalStatus.mother)

def overseasChild : CheckFederalStatus.Facts :=
  let h := { CheckFederalStatus.mother.household with
    unionAtMeasurement := .noMarriage, children := [⟨.byBirth,.neither,365,none,none⟩] }
  ⟨h,[⟨false,true,false,true,false⟩],none,[],false,false⟩

theorem unmarried_child_and_parent :
    CheckFederalStatus.run overseasChild = .ordinary ⟨.hoh,true,false⟩ ∧
    classify false overseasChild = needs3532 ∧
    classify false { overseasChild with parents := [⟨365,none,51,50,true,false⟩] } =
      .ordinary (.household true true) := by decide +kernel

structure Credit where
  individualWithNonresidentPeriod : Bool
  allowedAgainstNetTaxUnderThisPart : Bool
  rtcNumber : String
  transactionMustOccurWhollyInCalifornia : Bool
  otherwiseAllowableDollars : Nat
  californiaTaxable : Int
  totalTaxable : Int
  deriving Repr, ToJson, FromJson

inductive Allowed where
  | ownRule (rtcNumber : String)
  | full (amount : Nat)
  | proportional (fractionPer10000 dollars : Int)
  deriving Repr, DecidableEq, ToJson

def missing : Outcome Allowed := .needs "Verify the credit or apply its zero/negative-income worksheet."

def credit (x : Credit) : Outcome Allowed :=
  if !x.individualWithNonresidentPeriod || !x.allowedAgainstNetTaxUnderThisPart ||
      x.rtcNumber == "17052.11" then .outside
  else if x.rtcNumber.isEmpty then missing
  else if ["17053.5","18002"].contains x.rtcNumber then .special (.ownRule x.rtcNumber)
  else if x.transactionMustOccurWhollyInCalifornia || ["17052.10","17052.6"].contains x.rtcNumber
    then .special (.full x.otherwiseAllowableDollars)
  else if x.totalTaxable ≤ 0 then missing
  else
    let ratio := share x.californiaTaxable x.totalTaxable
    .ordinary (.proportional ratio (portion x.otherwiseAllowableDollars ratio))

def CreditLaw (x : Credit) (v : Outcome Allowed) : Prop :=
  let limited := x.allowedAgainstNetTaxUnderThisPart ∧ x.individualWithNonresidentPeriod ∧
    x.rtcNumber ≠ "17052.11"
  let separate := x.rtcNumber = "17053.5" ∨ x.rtcNumber = "18002"
  let whole := x.rtcNumber = "17052.10" ∨ x.rtcNumber = "17052.6" ∨
    x.transactionMustOccurWhollyInCalifornia
  (¬limited ∧ v = .outside) ∨ (limited ∧
    ((x.rtcNumber.isEmpty ∧ v = missing) ∨
     (¬x.rtcNumber.isEmpty ∧ ((separate ∧ v = .special (.ownRule x.rtcNumber)) ∨
      (¬separate ∧ ((whole ∧ v = .special (.full x.otherwiseAllowableDollars)) ∨
        (¬whole ∧ ((x.totalTaxable ≤ 0 ∧ v = missing) ∨
          (x.totalTaxable > 0 ∧ ∃ weight : Int,
            weight = min 10000 (nearest (pos x.californiaTaxable * 10000) x.totalTaxable) ∧
            v = .ordinary (.proportional weight (portion x.otherwiseAllowableDollars weight)))))))))))

theorem taxable_income_ratio (x : Credit) (v) : credit x = v ↔ CreditLaw x v := by
  unfold credit CreditLaw
  by_cases h : x.totalTaxable ≤ 0 <;> simp [share,h] <;> grind

def illustrative : Credit := ⟨true,true,"17054",false,400,62500,125000⟩
def limitation := rule CreditLaw credit taxable_income_ratio illustrative

theorem deductible_and_credit_bases :
    credit illustrative = .ordinary (.proportional 5000 200) ∧
    credit {illustrative with rtcNumber := "17052.10"} = .special (.full 400) ∧
    credit {illustrative with rtcNumber := "17052.11"} = .outside ∧
    credit {illustrative with rtcNumber := "18002"} = .special (.ownRule "18002") ∧
    credit {illustrative with totalTaxable := 0} = missing := by decide +kernel

end TaxLaw.CheckStateIndividual
