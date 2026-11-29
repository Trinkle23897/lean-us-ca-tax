import TaxLaw.EmployerWelfareFunds
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (Fund)

/-- §419A(d), (e), (h). Test key status at any point through
    this year and the first year for a §419A(c)(2) reserve. The
    §505(b) and bargaining exception concerns reserve eligibility,
    not the separate account rule. Amounts are in cents. -/
structure ReservedBenefit where
  coveredPostRetirementMedicalOrLife : Bool
  everKeyThroughPlanYear : Bool
  firstReserveYear : Option Nat
  meets505b : Bool
  collectiveGoodFaithFound : Bool
  lifeAcrossEmployerFunds : Nat
  medicalAllocatedToSeparate : Nat
  deriving Repr, ToJson, FromJson

structure MedicalReserve where
  separateAccountAndUse : Bool
  reserve505RequirementMet : Bool
  lifeWithinCap : Nat
  medicalAdditionWithoutCompensationLimit : Nat
  deriving DecidableEq, Repr, ToJson

def reserveEffects (q : ReservedBenefit) : MedicalReserve :=
  let funded := q.firstReserveYear.any (· ≤ 2025)
  let separate := funded && q.coveredPostRetirementMedicalOrLife && q.everKeyThroughPlanYear
  let nondiscrim := q.meets505b || q.collectiveGoodFaithFound
  ⟨separate,nondiscrim,if nondiscrim then min 5000000 q.lifeAcrossEmployerFunds else 0,
      if separate then q.medicalAllocatedToSeparate else 0⟩

def RequirementsDE (q : ReservedBenefit) (v : MedicalReserve) :=
  (v.separateAccountAndUse ↔ q.coveredPostRetirementMedicalOrLife ∧ q.everKeyThroughPlanYear ∧
    ∃ y, q.firstReserveYear=some y ∧ y ≤ 2025) ∧
  (v.reserve505RequirementMet ↔ q.meets505b ∨ q.collectiveGoodFaithFound) ∧
  v.lifeWithinCap = (if v.reserve505RequirementMet then min 5000000 q.lifeAcrossEmployerFunds else 0) ∧
  v.medicalAdditionWithoutCompensationLimit = (if v.separateAccountAndUse then q.medicalAllocatedToSeparate else 0)

theorem ever_key_since_first_reserve (q : ReservedBenefit) (v : MedicalReserve) :
    some (reserveEffects q) = some v ↔ RequirementsDE q v := by
  simp only [Option.some.injEq]
  have spec : RequirementsDE q (reserveEffects q) := by
    cases e:q.firstReserveYear <;> simp [RequirementsDE,reserveEffects,e]; grind
  constructor
  · rintro rfl;exact spec
  · generalize reserveEffects q = actual at *
    cases actual; cases v; simp only [RequirementsDE] at *
    grind

/-- The normal §419A(c)(5) caps use prior short-term disability
    and medical costs net of premiums, and SUB or severance costs
    from two eligible years among the previous seven. -/
structure DirectCosts where
  disability : Nat
  medical : Nat
  subYearA : Nat
  subYearB : Nat
  subA : Nat
  subB : Nat
  otherRegulatedLimits : Nat
  costsAfterExclusionsAndIndividualLimits : Bool
  deriving Repr, ToJson, FromJson

def safeAccount (q : DirectCosts) :=
  if q.costsAfterExclusionsAndIndividualLimits && q.subYearA != q.subYearB &&
     min q.subYearA q.subYearB ≥ 2018 && max q.subYearA q.subYearB < 2025
  then some (EmployeePlan.safeCents q.disability q.medical q.subA q.subB q.otherRegulatedLimits) else none

theorem selected_years_for_sub (x : DirectCosts) (n : Nat) :
    safeAccount x = some n ↔ x.costsAfterExclusionsAndIndividualLimits ∧
      2018 ≤ x.subYearA ∧ x.subYearA < 2025 ∧ 2018 ≤ x.subYearB ∧ x.subYearB < 2025 ∧
      x.subYearA ≠ x.subYearB ∧
      (let weighted := 7*x.disability+14*x.medical+15*(x.subA+x.subB)+40*x.otherRegulatedLimits
       40*n ≤ weighted ∧ weighted < 40*(n+1)) := by
  have h : EmployeePlan.safeCents x.disability x.medical x.subA x.subB x.otherRegulatedLimits = n ↔
      (let total := 7*x.disability+14*x.medical+15*(x.subA+x.subB)+40*x.otherRegulatedLimits
       40*n ≤ total ∧ total < 40*(n+1)) := by
    unfold EmployeePlan.safeCents;dsimp;omega
  simp [safeAccount,h];grind

/-- Maximum annual rate taken into account (§419A(c)(4)),
    with the 2025 benefit and contribution dollar limits. -/
def individualBenefitLimit (p : Bool × Nat) :=
  if p.1 then min 28000000 (p.2*3/4) else 10500000

theorem disability_and_severance (p : Bool × Nat) (n : Nat) :
    some (individualBenefitLimit p) = some n ↔
      (p.1 ∧ ∀ k, k ≤ n ↔ k ≤ 28000000 ∧ 4*k ≤ 3*p.2) ∨ (¬p.1 ∧ n*2=3*7000000) := by
  have limit (k : Nat) : k ≤ min 28000000 (p.2*3/4) ↔ k ≤ 28000000 ∧ 4*k ≤ 3*p.2 := by omega
  simp only [←limit]
  cases h:p.1 <;> simp [individualBenefitLimit,h]
  · omega
  · constructor
    · rintro rfl; simp
    · intro eq;have m:=eq n;have k:=eq (min 28000000 (p.2*3/4));omega

def medicalForOfficer : ReservedBenefit :=
  ⟨true,true,some 2021,false,true,8500000,1500000⟩
end TaxLaw.RetirementLaw
