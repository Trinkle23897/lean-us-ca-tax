import TaxLaw.SeparatePensionTax
namespace TaxLaw.RetirementLaw
open Lean
/-- 2025 illustration for an independent single, full-year resident,
    standard deduction, salaried income and one inherited distribution.
    The beneficiary exception to §72(t) applies. Payroll is wages only.
    Credits other than personal exemption are excluded. -/
structure BeneficiaryReturn where
  plans : DistributionPair
  wages : Nat
  ageAtYearEnd : Nat
  foregoingCoverageVerified : Bool
  deriving Repr, ToJson, FromJson

def ordinaryReturn (x : BeneficiaryReturn) (us ca : DistributionTax) : Personal.Input :=
  let b := California.Examples.owner
  let p := {b.household with
    head := {age := x.ageAtYearEnd}, wages := x.wages, pensions := us.regularPension}
  let a := Personal.supportAdjustment b.california.adjustments ((ca.regularPension:Int)-us.regularPension)
  {base := {b with
    household := p, federalItemize := some false, californiaItemize := some false,
    california := {b.california with adjustments := a}}}

/-- RTC §§17048(b)(1), 17062(b)(2), 17039(a): use the regular
    schedule when §17504(b) applies, even below the tax-table
    ceiling. The separate tax enters line 34 AFTER exemptions.
    Only the ordinary tax enters the minimum tax comparison. -/
def special540 (x : BeneficiaryReturn) (p : Personal.Input) (t : Personal.Output)
    (amount : Nat) : California.StateLine :=
  let c := t.california
  if x.plans.state.election == .regular then c else
    let ordinary := California.schedule (California.bands .single) c.worldTaxable
    let used := min ordinary (California.exemption p.base.household false t.federal.line.agi)
    let amt := California.addAMT ordinary c.source.tmt
    let left := ordinary-used+amount
    let total := left+amt+c.behavioralHealthTax
    {c with
      worldRegular := ordinary, source := {c.source with regular := ordinary},
      amt, exemptionCredit := used, creditsUsed := ⟨0,0,0,0,left⟩, totalTax := total, netTax := total}

/-- Form 4972 enters 1040 line 16. Form 6251 line 10 backs it
    out, so ordinary AMT is computed on the original base. -/
def apply4972 (u : Personal.Federal) (amount : Nat) : Personal.Federal :=
  let l := u.line
  {u with line := {l with
      regularTax := l.regularTax+amount,
      taxBeforeCredits := l.taxBeforeCredits+amount,
      incomeTaxAfterCredits := l.incomeTaxAfterCredits+amount,
      totalTax := l.totalTax+amount, netTax := l.netTax+amount}}

structure RecipientTax where
  assessed : DistributionTax × DistributionTax
  owner : Personal.Output
  deriving Repr, ToJson

def bothSpecial (x : BeneficiaryReturn) (a : DistributionTax × DistributionTax)
    (t : Personal.Output) : RecipientTax :=
  let f := apply4972 t.federal a.1.separateTax
  let c := special540 x (ordinaryReturn x a.1 a.2) t a.2.separateTax
  ⟨a,{t with federal:=f, california:=c, netTax:=f.line.netTax+c.netTax}⟩

def onlyBeneficiary (x : BeneficiaryReturn) :=
  x.foregoingCoverageVerified && x.plans.payment.event.recipient == .beneficiary &&
    x.ageAtYearEnd ≥ 18 &&
    (averaging x.plans.us.election || x.plans.us.estateTaxAttributedToDistribution == 0)

def wageAndPension (x : BeneficiaryReturn) : Except String RecipientTax :=
  match twoPensionTaxes x.plans with
  | none => .error "Check lump-sum eligibility, 1099-R boxes, death date and elections for this participant."
  | some amounts => do
    if !onlyBeneficiary x then
      .error "Verify a single adult full-year California beneficiary, wages, standard deduction, no other income, credits or unaveraged estate tax."
    else
      let r ← Personal.calculate (ordinaryReturn x amounts.1 amounts.2)
      if r.federal.line.nonrefundableCredits != 0 || r.federal.line.refundableCredits != 0 then
        .error "Compute credits separately on the income including the distribution."
      else .ok (bothSpecial x amounts r)

def SalariedBeneficiary (x : BeneficiaryReturn) (v : RecipientTax) :=
  onlyBeneficiary x ∧ JointChoice x.plans v.assessed ∧
    ∃ t, Personal.calculate (ordinaryReturn x v.assessed.1 v.assessed.2) = .ok t ∧
    t.federal.line.nonrefundableCredits = 0 ∧ t.federal.line.refundableCredits = 0 ∧
    v = bothSpecial x v.assessed t

theorem two_returns_through_ordinary (x : BeneficiaryReturn) (v : RecipientTax) :
    wageAndPension x = .ok v ↔ SalariedBeneficiary x v := by
  simp only [wageAndPension,SalariedBeneficiary,←two_schedules_one_method]
  cases twoPensionTaxes x.plans with
  | none => simp
  | some a =>
    cases onlyBeneficiary x <;> simp [Bind.bind,Except.bind]
    cases h:Personal.calculate (ordinaryReturn x a.1 a.2) with
    | error => simp; grind
    | ok y =>
      have eq : (bothSpecial x a y).assessed = a := rfl
      simp
      grind

theorem line16_and_minimum (x : BeneficiaryReturn) (a : DistributionTax × DistributionTax)
    (t : Personal.Output) :
    let l := (bothSpecial x a t).owner
    l.netTax = l.federal.line.netTax + l.california.netTax ∧
    l.federal.line.amt = t.federal.line.amt ∧
    l.federal.line.regularTax - a.1.separateTax = t.federal.line.regularTax ∧
    (x.plans.state.election ≠ .regular →
       l.california.worldRegular = California.schedule (California.bands .single) t.california.worldTaxable ∧
       l.california.amt = California.addAMT l.california.worldRegular t.california.source.tmt ∧
       l.california.creditsUsed.left ≥ a.2.separateTax) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · simp [bothSpecial,apply4972]
  · intro ok
    simp [bothSpecial,special540,ok]; omega

def inheritChoice (e : PensionMethod) : BeneficiaryReturn :=
  ⟨inheritedCash e,100000,35,true⟩
end TaxLaw.RetirementLaw
