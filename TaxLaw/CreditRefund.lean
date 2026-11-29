import TaxLaw.CreditCap

namespace TaxLaw.Conform
open Lean SourceReading

/-! FTB 3870 for calendar-year taxpayers. One irrevocable
    election for the full group amount; no assignment. Dollar
    inputs yield exact cents in each twenty-percent installment. -/
structure Claim where
  unit : GroupCredits
  timelyOriginalAllOrNoneElection : Bool
  testedYear : Nat
  netTaxRemaining : Nat
  otherDue : Nat
  sameTaxpayer : Bool
  deriving Repr, ToJson, FromJson

def converted (p : Claim) :=
  if p.timelyOriginalAllOrNoneElection && era p.unit.year == .fiveMillion then
    (capped p.unit).solelyBecauseOfCap else 0

def installment (origin today pool : Nat) :=
  if origin+3 ≤ today ∧ today < origin+8 then pool*20 else 0

structure DeferredCredit where
  limit : Capped
  regularCarryFromCap : Nat
  electedDollars : Nat
  annualCents : Nat
  toTaxCents : Nat
  toOtherCents : Nat
  refundedCents : Nat
  deriving DecidableEq, Repr, ToJson

def schedule (p : Claim) : DeferredCredit :=
  let a := capped p.unit
  let pool := converted p
  let year := if p.sameTaxpayer then installment p.unit.year p.testedYear pool else 0
  let tax := min year (p.netTaxRemaining*100)
  let other := min (year-tax) (p.otherDue*100)
  ⟨a,a.solelyBecauseOfCap-pool,pool,year,tax,other,year-tax-other⟩

def claimable (x : Claim) :=
  belongs x.unit && era x.unit.year == .fiveMillion && x.unit.year ≤ x.testedYear

def electionPIT : Article "CA:17039.5" := ⟨direct claimable schedule⟩
def electionCompany : Article "CA:23036.5" := ⟨electionPIT.rule⟩

def adjustAsMathError (claimedCents correctCents : Nat) :=
  if claimedCents == correctCents then none else some (claimedCents - correctCents)

def concurrentFilmCeiling (award regularUse bothElections : Nat) :=
  min bothElections (award-regularUse)

theorem split_original (x : Claim) :
    let r := schedule x
    r.electedDollars+r.regularCarryFromCap = r.limit.solelyBecauseOfCap ∧
      (r.electedDollars = 0 ∨ r.regularCarryFromCap = 0) := by
  simp only [schedule,converted]; split <;> omega

theorem pay_in_order (x : Claim) :
    let r := schedule x
    r.toTaxCents+r.toOtherCents+r.refundedCents = r.annualCents ∧
      (r.refundedCents > 0 → r.toTaxCents = x.netTaxRemaining*100 ∧ r.toOtherCents = x.otherDue*100) ∧
      (x.sameTaxpayer = false → r.annualCents = 0) := by
  cases h : x.sameTaxpayer <;> simp [schedule,h]; omega

theorem full_five (year pool : Nat) :
    installment year (year+2) pool = 0 ∧ installment year (year+8) pool = 0 ∧
    installment year (year+3) pool + installment year (year+4) pool +
      installment year (year+5) pool + installment year (year+6) pool +
      installment year (year+7) pool = pool*100 := by
  simp [installment]; omega

def annualClaim (p : Claim) : Except String DeferredCredit :=
  if !claimable p || p.unit.year != 2025 || !p.sameTaxpayer then
    .error "2025 originating year required. Check combined members, all credit limits, election and nonassignment."
  else .ok (schedule p)

def combinedClaim (elected : Bool) (paidYear : Nat) : Claim :=
  ⟨⟨2025,true,0,[⟨3000000,5000000,3000000⟩,⟨3000000,4000000,3000000⟩],0,true⟩,
    elected,paidYear,130000,20000,true⟩

theorem cap_is_not_unusable_tax :
    let x := schedule (combinedClaim true 2028)
    x.electedDollars = 1000000 ∧ x.limit.unavailableForOtherReasons = 3000000 ∧
    x.refundedCents = 5000000 := by decide +kernel

end TaxLaw.Conform
