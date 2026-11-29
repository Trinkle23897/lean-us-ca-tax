import TaxLaw.Income

/-! 三户公开合成样本。以 x3000 文件里的下标命名，从 0 开始。
    其他资格均沿用公开样本的假设。唯一改动是年长学生是否符合
    永久完全残疾的例外。下面的金额按联邦抵免、州抵免、两税净额排列。 -/
namespace AgeExamples
open TaxCode.Individual TaxLaw.Personal California

def students (younger older : Nat) (disabled : Bool) : List Dependent :=
  [{age := younger}, {age := older, student := true, disabled}]

def h684 (disabled : Bool) : Household :=
  {filing := .hoh, head := {age := 20}, dependents := students 16 23 disabled,
   wages := 9773, qualifiedTuition := [9000]}

def h1357 (disabled : Bool) : Household :=
  {filing := .qss, head := {age := 19}, dependents := students 2 22 disabled,
   wages := 15213, taxableInterest := 268, ordinaryDividends := 2147,
   qualifiedDividends := 2147, childCareExpenses := 2328, qualifiedTuition := [4000]}

def h2990 (disabled : Bool) : Household :=
  {filing := .hoh, head := {age := 19}, dependents := students 4 22 disabled,
   wages := 48706, ordinaryDividends := 3229, qualifiedDividends := 2583,
   qualifiedOvertime := 4154, stateLocalTaxes := 2238, mortgageInterest := 6065,
   qualifiedTuition := [1500]}

/-- 这三户均全年住在加州，无配偶和营业收入。按与原实验相同的规则填州表。 -/
def amounts (h : Household) : Option (Int × Int × Int) :=
  let kids := h.dependents.filter fun d => d.monthsWithTaxpayer ≥ 7 && qualifyingAge d h.head.age
  let earned : EarnedClaim := {
    earned := h.wages, investments := (h.taxableInterest + h.ordinaryDividends).toNat,
    daysInCalifornia := 365, qualifyingChildren := kids.length,
    childUnderSix := kids.any (·.age < 6), compensation := h.wages.toNat }
  let care : Care := {
    persons := (h.dependents.filter (·.age < 13)).length, expenses := h.childCareExpenses.toNat,
    ownEarnings := h.wages.toNat, jointSpouseEarnings := 0 }
  let ca : California.Facts := {
    residence := .resident, items := {propertyPaid := h.stateLocalTaxes.toNat},
    claims := {earned := some earned, care := some care} }
  let input : Input := {base := ⟨2025,[],h,ca,none,none⟩}
  (TaxLaw.Personal.calculate input).toOption.map
    (fun x => (x.federal.line.eitc, x.california.refundable.eitc, x.netTax))

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem older_student_684 :
    amounts (h684 false) = some (3324, 1220, -6635) ∧
    amounts (h684 true) = some (3910, 3324, -9325) := by decide +kernel

theorem older_student_1357 :
    amounts (h1357 false) = some (4328, 459, -8676) ∧
    amounts (h1357 true) = some (6090, 687, -10666) := by decide +kernel

theorem older_student_2990 :
    amounts (h2990 false) = some (0, 0, -1951) ∧
    amounts (h2990 true) = some (1134, 0, -3085) := by decide +kernel
end AgeExamples
