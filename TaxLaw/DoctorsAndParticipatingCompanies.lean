import TaxLaw.HealthDeductionsByMonth
namespace TaxLaw.AnnualTaxLaw
open Lean
/-- One assessment, with residual equivalent-insurance capacity
    per taxable year starting in the payment year. -/
structure Membership where
  corporation : Bool
  individualLicensedOrAllShareholdersLicensed : Bool
  participates1280_7 : Bool
  trustOfQualifyingMedicalCooperative : Bool
  deriving Repr, ToJson, FromJson

def admitted (company : Bool) (x : Membership) :=
  x.corporation==company && x.individualLicensedOrAllShareholdersLicensed &&
    x.participates1280_7 && x.trustOfQualifyingMedicalCooperative

structure Malpractice where
  member : Membership
  qualifyingContributionOrAssessment : Nat
  availablePremiumCaps : List Nat
  deriving Repr, ToJson, FromJson

def accumulated (p : Malpractice) (elapsed : Nat) :=
  min p.qualifyingContributionOrAssessment (p.availablePremiumCaps.take (min 6 elapsed)).sum

theorem oldest_permitted_year (p : Malpractice) (i : Nat) (e : i<p.availablePremiumCaps.length) :
    let previous := accumulated p i
    let unused := p.qualifyingContributionOrAssessment-previous
    accumulated p (i+1) =
      previous + if i<6 then min unused p.availablePremiumCaps[i] else 0 := by
  simp only [accumulated]
  by_cases h : i < 6
  · rw [ite_eq_left h,Nat.min_eq_right (by omega : i+1≤6),Nat.min_eq_right (by omega : i≤6),
        List.take_succ_eq_append_getElem e, List.sum_append]
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega
  · rw [ite_eq_right h,Nat.min_eq_left (by omega : 6≤i+1),Nat.min_eq_left (by omega : 6≤i)]
    omega

structure StillAvailable where
  throughLastYear : Nat
  currentDeduction : Nat
  remaining : Nat
  expired : Nat
  deriving Repr, ToJson, DecidableEq

def paidForCoverage (co : Bool) (p : Malpractice) : Option StillAvailable :=
  let n := p.availablePremiumCaps.length
  if !admitted co p.member || n==0 then none else
  let before := accumulated p (n-1)
  let total := accumulated p n
  let left := p.qualifyingContributionOrAssessment-total
  some ⟨before,total-before,if n<6 then left else 0,if n<6 then 0 else left⟩

theorem expires_after_five_more (co : Bool) (p : Malpractice) (v : StillAvailable) :
    paidForCoverage co p=some v ↔
    let n := p.availablePremiumCaps.length
    admitted co p.member ∧ 0<n ∧
    v.throughLastYear=accumulated p (n-1) ∧
    v.throughLastYear+v.currentDeduction=accumulated p n ∧
    v.remaining+v.expired+accumulated p n=p.qualifyingContributionOrAssessment ∧
    (n<6 → v.expired=0) ∧ (6≤n → v.remaining=0) := by
  obtain ⟨a,b,c,d⟩ := v
  let n := p.availablePremiumCaps.length
  have bound : accumulated p n ≤ p.qualifyingContributionOrAssessment := Nat.min_le_left _ _
  have mono : accumulated p (n-1) ≤ accumulated p n := by
    by_cases h : n=0
    · simp [h]
    · have le := oldest_permitted_year p (n-1) (by omega)
      rw [show n-1+1=n by omega] at le
      simp only at le
      omega
  unfold n at bound mono
  simp [paidForCoverage];grind

structure MalpracticeRefund where
  member : Membership
  refundThisYear : Nat
  deductedPreviouslyInRefundedPart : Nat
  residentInYearRefunded : Bool
  listRequestedByFTB : Bool
  deriving Repr,ToJson,FromJson

structure TrustNotice where
  taxableThisYear : Nat
  reportAndCopy : Bool
  ftbMayRequireWithholdingByRegulation : Bool
  submitNamesAndMembershipDates : Bool
  deriving Repr,ToJson,DecidableEq

def doctorNotice (co : Bool) (x : MalpracticeRefund) : Option TrustNotice :=
  if !admitted co x.member then none else
    some ⟨min x.refundThisYear x.deductedPreviouslyInRefundedPart, x.refundThisYear>0,
     x.refundThisYear>0 && !x.residentInYearRefunded, x.listRequestedByFTB⟩

theorem report_whole_refund (co : Bool) (x : MalpracticeRefund) (v : TrustNotice) :
    doctorNotice co x=some v ↔
    admitted co x.member ∧ v.taxableThisYear=min x.refundThisYear x.deductedPreviouslyInRefundedPart ∧
    (v.reportAndCopy ↔ x.refundThisYear>0) ∧
    (v.ftbMayRequireWithholdingByRegulation ↔ v.reportAndCopy ∧ ¬x.residentInYearRefunded) ∧
    (v.submitNamesAndMembershipDates ↔ x.listRequestedByFTB) := by
  rcases v with ⟨a,b,c,d⟩
  simp [doctorNotice];grind

def premiumYears (co : Bool) (n : Nat) : Malpractice :=
  ⟨⟨co,true,true,true⟩,23000,List.replicate n 3200⟩
def returnedPremium (co : Bool) : MalpracticeRefund := ⟨⟨co,true,true,true⟩,2000,1500,false,true⟩
end TaxLaw.AnnualTaxLaw
