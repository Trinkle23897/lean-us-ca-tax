import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalChildWorksheet

namespace TaxLaw.CheckFederalChildCredit
open Lean StatutoryCheck

open CheckFederalChildClaim CheckFederalChildWorksheet

structure Claim where
  taxpayer : Filer
  dependents : List Dependent
  amounts : Annual
  deriving Repr, ToJson, FromJson

inductive Case where
  | personal (x : Claim)
  | mirror (secretaryNetRevenueWithoutAndWith24Cents : Option (Int × Int))
  | samoa (approvedPromptDistribution : Option Bool) (secretaryEstimatedBenefitCents : Option Nat)
  deriving Repr, ToJson, FromJson

inductive Decision where
  | disallowed
  | used (counted : Count) (phaseoutCents totalCents : Nat) (credits : Amount)
  | treasuryRefund1324Cents (amount : Nat)
  deriving Repr, DecidableEq, ToJson

def plan := "核对财政部长是否已批准美属萨摩亚 2025 年迅速分发计划。"
def benefits := "需要财政部长对假设当地适用本条时所有合格居民受益额的估算。"
def revenue := "需要财政部长依属地政府资料确定的有无 §24 时的净收入。"
def ss := "核对是否可用 1040-SS 替代无需提交的 1040，以及波多黎各真实居住和美国应税收入。"

def foreignForm := "核对 Form 2555 第 44 行和住房扣除第 50 行，以及已计入的第 45、50 行合计。"
def shortForm (x : Claim) :=
  !x.amounts.form1040SSInsteadOf1040 ||
    (x.taxpayer.territory == .puertoRico && x.amounts.taxBeforeCreditsCents == 0 &&
      x.amounts.exclusion911AndHousingDeductionCents.isNone && x.amounts.payroll.allowed32Cents == 0)

def conflict (q : Comparison) :=
  s!"§24(b)、(d)、(h)(5) 的金额与 IRS 表不同，需要核实适用解释。每项按 1/100 美分计。法条内可抵 {q.statute.nonrefundableHundredthCent}、可退 {q.statute.refundableHundredthCent}。按表可抵 {q.printed.nonrefundableHundredthCent}、可退 {q.printed.refundableHundredthCent}。"

def result (q : Comparison) : Outcome Decision :=
  if q.statute = q.printed then .ordinary (.used q.people q.reducedByCents q.afterPhaseoutCents q.statute)
  else .needs (conflict q)

def knownPlan (x : Claim) : Outcome Decision :=
  if !allowedFiler x.taxpayer then .special .disallowed
  else if !shortForm x then .needs ss
  else if !consistent x.amounts then .needs foreignForm
  else match count x.taxpayer x.dependents with
    | .error m => .needs m
    | .ok s => result (calculate x.amounts x.taxpayer.jointSpouseId.isSome x.taxpayer.territory s)

def knownLaw (x : Claim) (y : Outcome Decision) : Prop :=
  (¬allowedClaims x.taxpayer ∧ y = .special .disallowed) ∨
  (allowedClaims x.taxpayer ∧
    ((¬shortForm x ∧ y = .needs ss) ∨ (shortForm x ∧ ¬consistent x.amounts ∧ y = .needs foreignForm) ∨
      (shortForm x ∧ consistent x.amounts ∧
      ((∃ m, countLaw x.taxpayer x.dependents (.error m) ∧ y = .needs m) ∨
       (∃ s, countLaw x.taxpayer x.dependents (.ok s) ∧
         let v := entitlement x.amounts x.taxpayer.jointSpouseId.isSome x.taxpayer.territory s
         (v.statute ≠ v.printed ∧ y = .needs (conflict v)) ∨
           (v.statute = v.printed ∧ y = .ordinary (.used s v.reducedByCents v.afterPhaseoutCents v.printed)))))))

theorem assessed (x : Claim) (y : Outcome Decision) : knownPlan x = y ↔ knownLaw x y := by
  have units (s : Count) :
    (calculate x.amounts x.taxpayer.jointSpouseId.isSome x.taxpayer.territory s).people = s := rfl
  simp only [knownPlan,knownLaw,←allowed_exact,←count_exact,←amounts_exact,result]
  cases count x.taxpayer x.dependents <;> simp [units] <;> grind

def withPlan (x : Claim) (a eligible : Bool) : Claim :=
  { x with taxpayer := { x.taxpayer with territory := .samoa (some a) eligible } }

def personal (x : Claim) : Outcome Decision :=
  match x.taxpayer.territory with
  | .samoa none e =>
    let yes := knownPlan (withPlan x true e)
    let no := knownPlan (withPlan x false e)
    if yes = no then yes else .needs plan
  | _ => knownPlan x

def personalLaw (x : Claim) (y : Outcome Decision) : Prop :=
  match x.taxpayer.territory with
  | .samoa none e =>
    (knownLaw (withPlan x true e) y ∧ knownLaw (withPlan x false e) y) ∨
    (y = .needs plan ∧ ¬∃ z, knownLaw (withPlan x true e) z ∧ knownLaw (withPlan x false e) z)
  | _ => knownLaw x y

theorem personal_exact (x : Claim) (y : Outcome Decision) :
    personal x = y ↔ personalLaw x y := by
  unfold personal personalLaw
  split <;> simp only [←assessed] <;> grind

def run : Case → Outcome Decision
  | .personal x => personal x
  | .mirror none => .needs revenue
  | .mirror (some (a,b)) => .ordinary (.treasuryRefund1324Cents (a-b).toNat)
  | .samoa none _ => .needs plan
  | .samoa (some false) _ => .outside
  | .samoa (some true) none => .needs benefits
  | .samoa (some true) (some n) => .special (.treasuryRefund1324Cents n)

def law (x : Case) (y : Outcome Decision) : Prop :=
  match x with
  | .personal c => personalLaw c y
  | .mirror facts =>
    (facts = none ∧ y = .needs revenue) ∨ (∃ (a b : Int) (v : Nat), facts = some (a,b) ∧
      (v : Int) = max 0 (a-b) ∧ y = .ordinary (.treasuryRefund1324Cents v))
  | .samoa approved estimate =>
    (approved = none ∧ y = .needs plan) ∨ (approved = some false ∧ y = .outside) ∨
    (approved = some true ∧ ((estimate = none ∧ y = .needs benefits) ∨
       ∃ n, estimate = some n ∧ y = .special (.treasuryRefund1324Cents n)))

theorem agrees (x : Case) (y : Outcome Decision) : run x = y ↔ law x y := by
  cases x with
  | personal c => exact personal_exact c y
  | mirror f =>
    cases f with
    | none => simp [law,run,eq_comm]
    | some f =>
      obtain ⟨a,b⟩ := f
      have val (m n : Int) (v : Nat) : (v:Int) = max 0 (m-n) ↔ v = (m-n).toNat := by omega
      simp [law,run,val,eq_comm,and_assoc]
  | samoa a v =>
    cases a with
    | none => simp [law,run,eq_comm]
    | some a => cases a <;> cases v <;> simp [law,run,eq_comm]

def filer : Filer := ⟨.ssn .beforeDue .unrestrictedWork,none,.citizenResident,.ordinary,false,false,
  ⟨none,none,false,false,false⟩⟩
def summerChild : Dependent := ⟨CheckFederalDependence.father false,true,.ssn .beforeDue .citizen,false,true⟩
def ordinaryIncome : Annual := ⟨4200000,none,0,0,4200000,0,⟨321300,0,0,0,0⟩,291300,191300,0,false,none,none⟩
def single : Claim := ⟨filer,[summerChild],ordinaryIncome⟩

theorem credit_follows_release :
    run (.personal single) = .ordinary (.used ⟨1,0⟩ 0 220000 ⟨10000000,12000000⟩) ∧
    run (.personal {single with dependents := [{summerChild with family := CheckFederalDependence.father true}]}) =
      .ordinary (.used ⟨0,0⟩ 0 0 ⟨0,0⟩) := by decide +kernel

theorem parent_tin_and_work_deadline :
    run (.personal {single with taxpayer := {filer with ownId := .itin .afterDue true}}) =
      .ordinary (.used ⟨0,1⟩ 0 50000 ⟨5000000,0⟩) ∧
    run (.personal {single with dependents := [{summerChild with idOnReturn := .ssn .dueDay .citizen}]}) =
      .ordinary (.used ⟨0,1⟩ 0 50000 ⟨5000000,0⟩) ∧
    run (.personal {single with taxpayer := {filer with ownId := .itin .afterDue false}}) =
      .special .disallowed := by decide +kernel

def pair (workPermission : Bool) : Claim :=
  let c := {CheckFederalDependence.family with
    home := {CheckFederalDependence.parentHouse with jointSpouseBorn := some ⟨1983,1,13⟩}}
  ⟨{filer with
     ownId := .itin .dueDay false, jointSpouseId := some (.ssn .beforeDue (.workWithDHS workPermission))},
    [{summerChild with family := c}], ordinaryIncome⟩

theorem one_working_number_on_joint_return :
    run (.personal (pair true)) = .ordinary (.used ⟨1,0⟩ 0 220000 ⟨10000000,12000000⟩) ∧
    run (.personal (pair false)) = .ordinary (.used ⟨0,1⟩ 0 50000 ⟨5000000,0⟩) ∧
    run (.personal {single with amounts :=
      {ordinaryIncome with exclusion911AndHousingDeductionCents := some 100000}}) =
      .ordinary (.used ⟨1,0⟩ 0 220000 ⟨10000000,0⟩) := by decide +kernel

def reportedDifference := calculate {ordinaryIncome with
  agiCents := 24000000, taxable32EarnedCents := 24000000,
  taxBeforeCreditsCents := 4600000, creditLimitWorksheetA2Cents := 4600000}
  false .ordinary ⟨1,1⟩

theorem child_only_ceiling_differs :
    reportedDifference.statute = ⟨0,2000000⟩ ∧ reportedDifference.printed = ⟨0,7000000⟩ ∧
    result reportedDifference = .needs (conflict reportedDifference) := by
  have h : reportedDifference.statute ≠ reportedDifference.printed := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp [result,h]

def puerto : Annual := ⟨0,none,0,3000000,0,0,⟨165000,0,45000,9750,0⟩,0,0,0,true,none,none⟩

theorem one_puerto_rico_child :
    (calculate puerto false .puertoRico ⟨1,0⟩).statute = ⟨0,17000000⟩ ∧
    (calculate {puerto with form1040SSInsteadOf1040 := false} false .ordinary ⟨1,0⟩).statute =
      ⟨0,0⟩ := by decide +kernel

theorem closed_branch_with_unknown_plan :
    run (.personal {single with taxpayer := {filer with
      territory := .samoa none true, history := {filer.history with taxYearsAfterLatestFraud := some 10}}}) =
      .special .disallowed ∧
    run (.personal {single with taxpayer := {filer with
      territory := .samoa none true, history := {filer.history with taxYearsAfterLatestFraud := some 11}}}) =
      .needs plan ∧
    run (.samoa (some false) none) = .outside ∧
    run (.mirror (some (10000,-4000))) = .ordinary (.treasuryRefund1324Cents 14000) := by decide +kernel

def foreignWorker : Annual :=
  {ordinaryIncome with
    agiCents := 6900000,taxable32EarnedCents := 6900000,taxBeforeCreditsCents := 800000,
    exclusion911AndHousingDeductionCents := some 13200000,housingDeduction2555Line50Cents := some 200000}

theorem housing_deduction_differs_from_exclusion :
    magi foreignWorker = 19900000 ∧ printedMagi foreignWorker = 20100000 ∧
    (calculate foreignWorker false .ordinary ⟨1,0⟩).statute = ⟨22000000,0⟩ ∧
    (calculate foreignWorker false .ordinary ⟨1,0⟩).printed = ⟨21500000,0⟩ := by decide +kernel

theorem next_two_years :
    disallowed {filer.history with taxYearsAfterLatestRecklessOrIntentionalDisregard := some 0} = false ∧
    disallowed {filer.history with taxYearsAfterLatestRecklessOrIntentionalDisregard := some 2} = true ∧
    disallowed {filer.history with taxYearsAfterLatestRecklessOrIntentionalDisregard := some 3} = false :=
  by decide +kernel

def childCredit : Rule := rule law run agrees (.personal single)

end TaxLaw.CheckFederalChildCredit
