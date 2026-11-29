import TaxLaw.WageAuthority
namespace TaxLaw.Payroll
open SourceReading

inductive Account where
  | pool (unemploymentBased : Bool)
  | guaranty (fulfilledLastYear : Bool)
  | reserve (compensationThroughout : Bool) (highestInOneYear : Nat)
structure Experience where
  findingSecretary : Bool
  precedingYears : Nat
  shortenedNewEntrantPermitted : Bool
  stateReasonableNewBasis : Bool
  account : Account
  balance : Nat
  measuredPayroll : Nat
  rateBP : Nat
  cpeoForWorksite : Bool
  mayCollectAndRemit : Bool
def qualifies (x : Experience) :=
  let termOK := x.precedingYears ≥ 3 || (x.shortenedNewEntrantPermitted && x.precedingYears ≥ 1)
  let ratio := decide (40*x.balance ≥ x.measuredPayroll)
  let reason := match x.account with
    | .pool b => b
    | .guaranty b => b && ratio
    | .reserve b highest => b && ratio && x.balance ≥ 5*highest
  x.findingSecretary && (!x.cpeoForWorksite || x.mayCollectAndRemit) &&
    ((termOK && reason) || (x.stateReasonableNewBasis && x.rateBP ≥ 100))
def experience : Article "US:3303" := ⟨direct (fun _ : Experience => true) qualifies⟩
theorem no_guarantee (x : Experience) (g : x.account = .guaranty false)
    (notNew : x.stateReasonableNewBasis = false) : qualifies x = false := by
  simp [qualifies,g,notNew]

structure Program where
  approved : Bool
  reasonableNoticeHearing : Bool
  amendmentMissingOrOtherMaterialDefault : Bool
  a5ApplicationOnly : Bool
  administrativeExhausted : Bool
  judicialTimeExpired : Bool
  courtPending : Bool
def refuse (v : Program) :=
  v.reasonableNoticeHearing &&
  (v.amendmentMissingOrOtherMaterialDefault ||
   (v.a5ApplicationOnly && v.administrativeExhausted && v.judicialTimeExpired && !v.courtPending))
def annualCertification : Article "US:3304" :=
  ⟨direct Program.approved (fun u => ("October 31",!refuse u))⟩
def petition : Article "US:3310" :=
  ⟨direct (fun q : Bool × Nat × Bool × Bool => q.1 && q.2.1 ≤ 60)
     (fun (_,_,substantial,goodCause) =>
       (["Court of appeals of state","D.C. circuit"],substantial,goodCause,["affirm","set aside"]))⟩
def interstate : Article "US:3305" :=
  ⟨direct (fun q : Bool × Bool × Nat => q.1 && q.2.1) (fun q => q.2.2)⟩
theorem pending_court (v : Program) (h : v.courtPending)
    (a : v.amendmentMissingOrOtherMaterialDefault = false) :
    refuse v = false := by simp [refuse,h,a]

inductive No3309 where
  | religiousSchoolOrChurch | orderOrMinister | governmentPostExcepted
  | rehabilitation | workProgram | inmate | none
  deriving DecidableEq
structure Reimburse where
  excludedOnlyForGovernmentOrCharity : Bool
  government : Bool
  tribe : Bool
  thisYearWeeksAtFour : Nat
  priorWeeksAtFour : Nat
  excepted : No3309
def stateService (v : Reimburse) :=
  v.excludedOnlyForGovernmentOrCharity && v.excepted == .none &&
    (v.government || v.tribe || 20 ≤ max v.thisYearWeeksAtFour v.priorWeeksAtFour)
def election3309 : Article "US:3309" :=
  ⟨direct stateService (fun x => ("state coverage and reimbursement election",x.tribe))⟩
end TaxLaw.Payroll
