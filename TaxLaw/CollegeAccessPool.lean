import TaxLaw.FoodBankMonth
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives (College Allowed allocated half creditReduction grant)

/-- One complete certificate. The supplied balance is measured in
    first-arrival order across income, corporation and insurance credits. -/
structure Admission where
  contribution : College
  periodCapacity : Nat
  certificateCalendarYear : Nat
  deriving Repr,ToJson,FromJson

structure AccessAllocation where
  award : Allowed
  current : Posting
  sharedBalance : Nat
  certifyWithinDays : Nat
  agencyCopyDue : Nat
  sendToInsuranceDepartment : Bool
  subjectToAPA : Bool
  repealDate : Nat
  deriving DecidableEq,Repr,ToJson

def admit (insurance : Bool) (x : Admission) : Option AccessAllocation :=
  let c := x.contribution
  if allocated c then
    let a := if insurance then grant (half c).earned (some 6) else half c
    some ⟨a,post a x.periodCapacity 0,c.remainingGroupedAllocation-a.earned,
       45,(x.certificateCalendarYear+1)*10000+301,insurance,false,20281201⟩
  else none

theorem certificate_and_capacity (insurance : Bool) (x : Admission) (v : AccessAllocation) :
    admit insurance x=some v ↔
      let c := x.contribution
      let n := (c.paidWithApproval+1)/2
      let r := if insurance then 0 else c.paidWithApproval
      2017≤c.year ∧ c.year<2028 ∧ c.authorityCertified ∧
      n≤c.remainingGroupedAllocation ∧ c.remainingGroupedAllocation≤500000000 ∧
      v=⟨grant n (some 6) r (!insurance),⟨min x.periodCapacity n,n-x.periodCapacity,0⟩,
       c.remainingGroupedAllocation-n,45,(x.certificateCalendarYear+1)*10000+301,insurance,false,20281201⟩ := by
  cases insurance <;> simp [admit,allocated,half,grant,post] <;> grind

theorem every_admission_balances (insurance : Bool) (x : Admission)
    (h : admit insurance x=some result) :
    result.sharedBalance+result.current.used+result.current.carried=x.contribution.remainingGroupedAllocation := by
  obtain ⟨_,_,_,hn,_,rfl⟩ := (certificate_and_capacity insurance x result).mp h
  dsimp; omega

/-- The General Fund transfer includes certified personal and corporate
    credits. Eligible costs and outreach are limited by their appropriations. -/
structure SpecialFund where
  revenue : Nat
  certifiedPIT : Nat
  certifiedCorporations : Nat
  fiveAgenciesAppropriatedCosts : Nat
  authorityAppropriatedOutreach : Nat
  deriving Repr,ToJson,FromJson

structure Distribution where
  revenuesArticleXVI : Nat
  administration : Nat
  outreach : Nat
  continuousStudentAid : Nat
  deriving DecidableEq,Repr,ToJson

def distribute (x : SpecialFund) : Option Distribution :=
  let general := x.certifiedPIT+x.certifiedCorporations
  let required := general + x.fiveAgenciesAppropriatedCosts+x.authorityAppropriatedOutreach
  if x.revenue<required then none
  else some ⟨general,x.fiveAgenciesAppropriatedCosts,x.authorityAppropriatedOutreach,x.revenue-required⟩

theorem four_destinations (x : SpecialFund) (v : Distribution) :
    distribute x=some v ↔
      v.revenuesArticleXVI=x.certifiedPIT+x.certifiedCorporations ∧
      v.administration=x.fiveAgenciesAppropriatedCosts ∧
      v.outreach=x.authorityAppropriatedOutreach ∧
      v.revenuesArticleXVI+v.administration+v.outreach+v.continuousStudentAid=x.revenue := by
  cases v
  simp [distribute]; omega

/-- Regs. 1.170-1(h)(3), 1.164-3(j). Individual cash payment satisfying
    170(c), no other consideration. The converted component is before
    the 164 limitation. Prior liability extinguished now counts as used. -/
structure CreditForCash where
  payment : Nat
  expected : Nat
  usedCurrentOrPrior : Nat
  electItemizedSafeHarbor : Bool
  deriving Repr,ToJson,FromJson

def deductComponents (x : CreditForCash) : Option (Nat × Nat) :=
  if x.usedCurrentOrPrior>x.expected then none else
    let denied := creditReduction x.payment x.expected
    some (x.payment-denied,if x.electItemizedSafeHarbor then min denied x.usedCurrentOrPrior else 0)

theorem exchanged_credit (x : CreditForCash) (v : Nat × Nat) :
    deductComponents x=some v ↔ x.usedCurrentOrPrior≤x.expected ∧
      ((100*x.expected≤15*x.payment ∧ v=(x.payment,0)) ∨
      (100*x.expected>15*x.payment ∧
       v=(x.payment-x.expected,if x.electItemizedSafeHarbor then min x.payment x.usedCurrentOrPrior else 0))) := by
  cases v
  simp [deductComponents,creditReduction]; grind

theorem components_bounded (x : CreditForCash) (h : deductComponents x=some (gift,salt)) :
    gift+salt≤x.payment := by
  have := (exchanged_credit x (gift,salt)).mp h
  grind

def allocatedExample (room : Nat) : Admission := ⟨⟨2025,40000,room,true⟩,10000,2025⟩
end TaxLaw.StateCreditLaw
