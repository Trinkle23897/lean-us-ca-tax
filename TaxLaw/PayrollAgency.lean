import TaxLaw.CreditRefund

namespace TaxLaw.Conform
open SourceReading Lean

structure Application where
  statusBackgroundExperienceLocationAudits : Bool
  agreesBondReview : Bool
  agreesReporting : Bool
  accrualOrApproved : Bool
  agreesPeriodicVerification : Bool
  agreesTimelyWrittenNotice : Bool
  applied : Bool
  secretaryCertified : Bool
  suspendedOrRevoked : Bool

def qualifications (a : Application) :=
  a.statusBackgroundExperienceLocationAudits && a.agreesBondReview && a.agreesReporting &&
    a.accrualOrApproved && a.agreesPeriodicVerification && a.agreesTimelyWrittenNotice

def certified (a : Application) := a.applied && a.secretaryCertified && !a.suspendedOrRevoked
def publishNameAddress (a : Application) := a.secretaryCertified || a.suspendedOrRevoked

def precedingBondBasisYear (d : California.Date) := if d.month < 4 then d.year-2 else d.year-1

def requiredBondCents (group3511LiabilityCents : Nat) :=
  max 5000000 (min 100000000 ((group3511LiabilityCents+19)/20))

theorem ceiling_floor (liability : Nat) :
    5000000 ≤ requiredBondCents liability ∧ requiredBondCents liability ≤ 100000000 := by
  unfold requiredBondCents; omega

structure Compliance where
  filer : Application
  group3511LiabilityCents : Nat
  acceptableBondCents : Nat
  mostRecentIndependentAuditProvided : Bool
  timelyQuarterlyAssertionAndAttestation : Bool
  applicableDutiesMet : Bool

def ongoing (u : Compliance) :=
  qualifications u.filer && u.acceptableBondCents ≥ requiredBondCents u.group3511LiabilityCents &&
    u.mostRecentIndependentAuditProvided && u.timelyQuarterlyAssertionAndAttestation &&
    u.applicableDutiesMet

def certifiedPEO : Article "US:7705" :=
  ⟨direct (fun _ : Compliance => true) (fun c =>
    (certified c.filer,requiredBondCents c.group3511LiabilityCents,ongoing c,publishNameAddress c.filer))⟩

/-- Wage, employment-tax and required-benefit responsibility
    must be independent of any payment from the customer. -/
def coveredContract (written wages taxes benefits sharedRecruitHireFire records agrees3511 : Bool) :=
  written && wages && taxes && benefits && sharedRecruitHireFire && records && agrees3511

structure Site where
  certifiedAgency : Bool
  employeeWorksUnderQualifyingContractAtSite : Bool
  related267or707With10Percent : Bool
  selfEmployedThere : Bool
  subjectToContracts : Nat
  totalAfter414qExclusions : Nat
  paidByAgency : Nat
  reimbursedByCustomer : Nat
  coveredCredit : Bool
  deriving Repr, ToJson, FromJson

def validSite (p : Site) := p.totalAfter414qExclusions > 0 &&
  p.subjectToContracts ≤ p.totalAfter414qExclusions
def forCustomer (p : Site) :=
  p.certifiedAgency && p.employeeWorksUnderQualifyingContractAtSite &&
    !p.related267or707With10Percent && !p.selfEmployedThere
def worksite (p : Site) :=
  forCustomer p && 100*p.subjectToContracts ≥ 85*p.totalAfter414qExclusions

structure PayrollRoles where
  agencyEmploymentTaxBase : Nat
  exclusiveEmployerForAgencyRemittances : Bool
  customerCreditWages : Nat
  agencySucceedsOnEntryCustomerOnExit : Bool
  deriving DecidableEq, Repr, ToJson

def decide3511 (p : Site) : PayrollRoles :=
  let site := worksite p
  ⟨if forCustomer p then p.paidByAgency else 0,site,
    if site && p.coveredCredit then min p.paidByAgency p.reimbursedByCustomer else 0,site⟩

def customerAgency : Article "US:3511" := ⟨direct validSite decide3511⟩

def jobCount (n : Nat) : Site := ⟨true,true,false,false,n,100,10000,9000,true⟩
def employerRoles (p : Site) : Except String PayrollRoles :=
  if validSite p then .ok (decide3511 p) else .error "Check contract counts and work site after exclusions"

theorem payroll_threshold :
    decide3511 (jobCount 84) = ⟨10000,false,0,false⟩ ∧
    decide3511 (jobCount 85) = ⟨10000,true,9000,true⟩ := by decide +kernel

theorem self_excluded (x : Site) (self : x.selfEmployedThere = true) :
    (decide3511 x).agencyEmploymentTaxBase = 0 ∧ worksite x = false := by
  simp [decide3511,worksite,forCustomer,self]

end TaxLaw.Conform
