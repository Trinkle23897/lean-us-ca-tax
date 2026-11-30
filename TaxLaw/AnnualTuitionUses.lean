import TaxLaw.ExemptionComponents
import TaxLaw.TraditionalContributionYears
import TaxLaw.EducationRollover
import TaxLaw.CredentialStudy
import TaxLaw.ClassroomUse

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ExclusionLaw
open California (Date)

/-- A reconciled distribution with earnings already apportioned among
    disjoint uses. All assistance and allocations refer to the same costs. -/
def schoolFactsOK (p : Savings.Facts) :=
  p.date.valid && (p.date.year==2025 || p.date.year==2026) &&
    p.earnings≤p.total && p.allocatedUS≤p.total && p.allocatedCA≤p.total &&
    (![Savings.Exception.none,.death,.disability].contains p.exception || p.allocatedUS+p.allocatedCA==0)

structure Study529 where
  institution481 : Bool := false
  titleIV : Bool := false
  advanced : FurtherStudy := .other
  advancedCost : Nat := 0
  k : SchoolDraw
  tutorHasLicense : Bool := false
  tutorHasTaught : Bool := false
  credential : Credentialing
  trade : Vocational
  qualifiedBenefits : Nat := 0
  assistance25A : Nat := 0
  usedForCredit25A : Nat := 0
  otherESADistribution : Nat := 0
  commonCostsToESA : Nat := 0
  deriving Repr, ToJson, FromJson

structure TuitionYear where
  plan : Plan529
  payee : UseOf529
  reporting : PlanReporting
  gift : AnnualGift
  distributionAtDeath : Bool := false
  changedTo : Relationship529 := .self
  sameOrHigher : Bool := true
  payment : Savings.Facts
  study : Study529
  rollover : Option Rollover := none
  refund : Option Refund529 := none
  roth : Option Pension.School := none
  iraOwner : Contribution219
  allOtherIRA : Nat := 0
  deriving Repr, ToJson, FromJson

namespace TuitionYear
def year (x : TuitionYear) := x.payment.date.year
def school (x : TuitionYear) := x.study.institution481 && x.study.titleIV
def high (x : TuitionYear) :=
  if x.school then furtherStudy (x.study.advanced,x.study.advancedCost) else 0
def annualRoom (x : TuitionYear) :=
  min x.iraOwner.limit x.iraOwner.compensationRoom - x.allOtherIRA
def redeem (x : TuitionYear) (ca : Bool) (t : Rollover) :=
  match t.to with
  | .another529 => transferred t
  | .eligibleABLE paid _ =>
    if ca && x.year>2025 then 0 else
    transferred {t with to:= .eligibleABLE paid (if x.year==2025 then 19000 else 20000)}
def studyCost (x : TuitionYear) (ca : Bool) : Option Allocation529 := do
  let s := x.study
  let k ← classroom ca {s.k with date:=x.payment.date}
  let c ← recognized ca {s.credential with distribution:=x.payment.date}
  let v ← skills ca {s.trade with year:=x.year}
  guard (s.qualifiedBenefits≤x.payment.total)
  let issuer := x.plan.issuer != .stateOrAgency
  return ⟨x.year,issuer,x.high+(if issuer then 0 else k)+c+v.1,
    s.assistance25A,s.usedForCredit25A,s.qualifiedBenefits,x.payment.total-s.qualifiedBenefits,
    s.otherESADistribution,s.commonCostsToESA⟩

def qualifies (x : TuitionYear) (ca : Bool) : Option Nat := do
  guard (recognizedPlan x.plan && (deferredBy529 x.payee).2 && schoolFactsOK x.payment)
  match x.rollover,x.refund,x.roth with
  | some t,none,none =>
    guard (t.amountTransferred≤x.payment.total)
    return x.redeem ca t
  | none,some r,none =>
    guard (r.distributedForYear==x.payment.total)
    return restoredAmount r
  | none,none,some p =>
    guard (p.amount==x.payment.total && p.earnings==x.payment.earnings && p.paid.stamp==x.payment.date.stamp &&
      p.opened.valid && x.year==x.iraOwner.year && p.priorRollovers≤35000)
    return if ca then 0 else Pension.cap p x.annualRoom
  | none,none,none =>
    let a ← x.studyCost ca
    let b ← assignCash a
    return b.1+b.2.1
  | _,_,_ => none

def charge (x : TuitionYear) (ca : Bool) := (x.qualifies ca).map (Savings.charge ca x.payment)
def taxable (x : TuitionYear) (ca : Bool) :=
  (x.charge ca).map (fun z => (z.taxableEarnings,z.additionalTax))

end TuitionYear

theorem tuition_earnings_conserved (x : TuitionYear) (ca : Bool) (r : Savings.Charge)
    (h : x.payment.earnings≤x.payment.total) (ok : x.charge ca=some r) :
    r.capitalReturned+r.exemptEarnings+r.taxableEarnings=x.payment.total ∧
      r.subjectToIncrease≤r.taxableEarnings := by
  unfold TuitionYear.charge at ok
  cases key : x.qualifies ca with
  | none => simp [key] at ok
  | some n =>
    simp [key] at ok
    subst r
    exact Savings.principal_untaxed ca x.payment n h

def childCurriculum (year : Nat) : TuitionYear :=
  let d : Date := ⟨year,8,20⟩
  let s : Study529 :=
    { k:=⟨d,true,.curriculum,15000,0⟩,
      credential:=⟨.other,.unlisted,.other,d,0⟩,trade:=⟨year,0,0,0,false⟩ }
  { plan:=stateEducation, payee:= .ordinaryBeneficiary, reporting:=⟨true,false,false,true⟩,
    gift:=⟨95000,95000,none⟩,payment:=⟨d,15000,6000,.none,0,0⟩,study:=s,
    iraOwner:={activeIRA 86000 with year:=year,ageAtClose:=23} }

def transferredToAble (year : Nat) : TuitionYear :=
  {childCurriculum year with rollover:=some ⟨.eligibleABLE 4000 0,.self,60,15000,false⟩}

theorem curriculum_and_rollover_across_years :
    (childCurriculum 2025).taxable false=some (2000,200) ∧
    (childCurriculum 2026).taxable false=some (0,0) ∧
    (childCurriculum 2026).taxable true=some (6000,150) ∧
    (transferredToAble 2025).taxable true=some (0,0) ∧
    (transferredToAble 2026).taxable true=some (6000,150) ∧
    (transferredToAble 2026).taxable false=some (0,0) := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
