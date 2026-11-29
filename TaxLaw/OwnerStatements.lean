import TaxLaw.SeparateReports
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
inductive Business where
  | general | llcPartners | disregarded | subS | c | cooperative
  deriving Repr,ToJson,FromJson,DecidableEq
structure Entity where
  form : Business
  taxableClose : Date
  caPart11OrRegisteredDoingBusinessOrOrganized : Bool
  disregardedOwnerIsPartnerLLCPartnershipOrS : Bool
  caShortPeriod24634 : Bool
  federalShortDue : Option Date
  federalForeignPartnership : Bool
  usSourceOrConnectedGross : Bool
  federalPartnerExceptionApplicable : Bool
  deriving Repr,ToJson,FromJson
def after (d : Date) (n : Nat) := months {d with day := 15} n
def partners (k : Business) := k == .general || k == .llcPartners
def partnership (x : Entity) :=
  partners x.form && (!x.federalForeignPartnership || x.usSourceOrConnectedGross) &&
     !x.federalPartnerExceptionApplicable
def stateDue (x : Entity) :=
  let d := x.taxableClose
  if !x.caPart11OrRegisteredDoingBusinessOrOrganized then none
  else if x.caShortPeriod24634 then some (x.federalShortDue.getD (after d 4))
  else
  let pass := partners x.form || x.form == .subS ||
     (x.form==.disregarded && x.disregardedOwnerIsPartnerLLCPartnershipOrS)
  some (after d (if pass then 3 else if x.form==.cooperative then 9 else 4))
def memberBy (x : Business) (actual due : Date) :=
  if x==.subS then some actual else if partners x then some due else none
def reportsUS : Article "US:6031" :=
 ⟨direct (fun q : Entity × Date => partnership q.1) (fun q => ("Annual and owner or nominee information",q.2))⟩
def sharesUS : Article "US:6037" :=
 ⟨direct (fun q : Business × Date => q.1==.subS)
    (fun q => ("Annual and every shareholder during year by actual filing",q.2))⟩
def corporationCA : Article "CA:18601" :=
 ⟨direct (fun x : Entity => [.c,.cooperative,.subS].contains x.form) stateDue⟩
def partnersCA : Article "CA:18633" := ⟨direct (fun x : Entity => x.form==.general) stateDue⟩
def limitedCA : Article "CA:18633.5" :=
 ⟨direct (fun x : Entity => x.form==.llcPartners || x.form==.disregarded) stateDue⟩
def reclass : Article "CA:18602" :=
 ⟨direct (fun x : Bool × Nat × Date => x.1) (fun (_ch2MistakeInsteadOf3,amount,d) => (23501,amount,d))⟩
def filingExtra : Article "CA:18604" :=
 ⟨direct (fun q : Date × Nat => q.2 ≤ 7) (fun (fixed,aggregateMonthsGranted) =>
    (months fixed aggregateMonthsGranted,fixed))⟩
def wages : Article "CA:18632" :=
 ⟨direct (fun wageWithholding : Bool => wageWithholding) (fun _ => "UIC Division 6. Employment Development Department.")⟩
theorem k1_deadlines (actual due : Date) :
    memberBy .subS actual due = some actual ∧ memberBy .general actual due = some due := by
  simp [memberBy,partners]
theorem no_foreign_business (x : Entity) (a : x.federalForeignPartnership)
    (b : !x.usSourceOrConnectedGross) : partnership x = false := by
  simp at b; simp [partnership,a,b]
end TaxLaw.ReturnsData
