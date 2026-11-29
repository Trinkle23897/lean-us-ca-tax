import TaxLaw.FamilyReturn
namespace TaxLaw.FilingCredit
open Lean
open TaxCode.Individual

theorem eligible_without_child_ssn (x : Personal.Input) (h : Household) (q : Kin.Qualifications)
    (e a : Int) (qc : q.qualifyingBeforeSSN) (no : q.usEarnedChild = false)
    (work : x.elections.headEmploymentSSN) (jointOK : h.filing = .mfj → x.elections.spouseEmploymentSSN)
    (ordinary : x.credits.ineligibleForEIC = false)
    (identified : x.credits.family?.all Details.admitEIC)
    (foreign : Personal.has2555 x = false)
    (assets : D.disqualifiedIncome h + x.credits.otherDisqualifyingInvestment ≤ D.eicInvestmentLimit)
    (apart : Kin.eligibleSeparate ((x.kin.map (fun k => Kin.statusFor32 k h.filing)).getD h.filing)
              ((x.kin.map (·.apart)).getD .noException) 1) :
    some (Personal.earnedCredit x h e a (some [q])) = worksheetA 0 (h.filing == .mfj) e a := by
  have all : (h.filing == .mfj && !x.elections.spouseEmploymentSSN) = false := by
    by_cases m : h.filing = .mfj <;> simp [m,jointOK]
  simp [public_worksheet,Personal.earnedCredit,work,all,ordinary,identified,foreign,
    show ¬ D.eicInvestmentLimit < D.disqualifiedIncome h + x.credits.otherDisqualifyingInvestment by omega,
    no,qc,apart]

theorem fewer_than_25 (d : California.Date) (birthday : d.year = 2001) :
    Kin.filerAge32 d = true ↔ d.month = 1 ∧ d.day = 1 := by simp [Kin.filerAge32,birthday]

set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 9000000

theorem separating_with_itin :
    creditsOf (exampleWith (filing workId) .itin true) = some (10000,649,0,1162,1189,-3000) ∧
    creditsOf (exampleWith (filing workId) .atin) = some (10000,649,0,211,0,-860) := by decide +kernel

theorem on_deadline :
    creditsOf (exampleWith (filing workId)) = some (10000,3409,1125,1162,1189,-6885) ∧
    creditsOf (exampleWith (filing workId) .issuedOnDeadline) = some (10000,3409,0,1162,1189,-5760) ∧
    (Personal.calculate (exampleWith (filing workId) .issuedOnDeadline false 50000)).toOption.map
      (fun t => (t.federal.line.ctc,t.federal.line.odc)) = some (0,500) := by decide +kernel

theorem separate_histories :
    creditsOf (exampleWith childDenied) = some (10000,3409,0,1162,1189,-5760) ∧
    creditsOf (exampleWith federalDenied) = some (10000,0,1125,1162,1189,-3476) ∧
    creditsOf (exampleWith stateDenied) = some (10000,3409,1125,0,0,-4534) := by decide +kernel

theorem election_effects :
    creditsOf (exampleWith (waiver true false)) = some (10000,4328,1700,1162,1189,-8379) ∧
    creditsOf (exampleWith (waiver false true)) = some (10000,3409,1125,509,1189,-6232) ∧
    creditsOf (exampleWith (combat false false)) = some (10000,3409,1700,1162,1189,-7460) := by decide +kernel

theorem one_joint_worker :
    creditsOf (exampleWith oneNumber) = some (10000,0,1125,1162,1189,-3476) ∧
    creditsOf (exampleWith twoNumbers) = some (10000,3409,1125,1162,1189,-6885) := by decide +kernel
end TaxLaw.FilingCredit
