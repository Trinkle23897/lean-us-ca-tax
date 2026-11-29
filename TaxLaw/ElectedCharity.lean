import TaxLaw.SpecialAssociations

namespace TaxLaw.TaxExempt
open SourceReading Lean

structure Expense where
  purpose : Nat
  advocacy : Nat
  grassroots : Nat
  deriving Repr, FromJson, ToJson

def allowanceCents (purpose : Nat) :=
  min 100000000 (20 * min 500000 purpose +
    15 * min 500000 (purpose-500000) +
    10 * min 500000 (purpose-1000000) + 5*(purpose-1500000))
def excessQuarterCents (s : Expense) :=
  let budget := allowanceCents s.purpose
  max (400*s.advocacy - 4*budget) (400*s.grassroots - budget)

structure Years where
  current : Expense
  preceding : List Expense
  eligibleElectionThroughFourYears : Bool
  expensesAndAbsenceOfAffiliatesReviewed : Bool
  deriving Repr, ToJson, FromJson

structure Limits where
  currentNontaxableCents : Nat
  currentExcessQuarterCents : Nat
  currentFederalExciseCents : Nat
  stateExciseCents4911 : Nat
  fourYearExceedsTotal : Bool
  fourYearExceedsGrassroots : Bool
  denialTriggerUSCA : Bool
  deriving Repr, ToJson, DecidableEq

def exciseCents (s : Expense) := (excessQuarterCents s + 8)/16
def limits (ys : Years) : Limits :=
  let all := ys.current :: ys.preceding
  let budget := (all.map (fun y => allowanceCents y.purpose)).sum
  let a := decide (200*(all.map Expense.advocacy).sum > 3*budget)
  let b := decide (800*(all.map Expense.grassroots).sum > 3*budget)
  ⟨allowanceCents ys.current.purpose,excessQuarterCents ys.current,exciseCents ys.current,0,
    a,b,a || b⟩

def fullTest (q : Years) :=
  q.eligibleElectionThroughFourYears && q.expensesAndAbsenceOfAffiliatesReviewed &&
    q.preceding.length == 3 &&
    (q.current :: q.preceding).all (fun a => a.grassroots ≤ a.advocacy && a.advocacy ≤ a.purpose)
def election (q : Years) : Except String Limits :=
  if fullTest q then .ok (limits q) else
    .error "Requires four full equally tested §501(h) election years. Confirm §4911(d/e) classifications and absence of affiliates."
def lobbying : Article "CA:23704.5" :=
  ⟨direct fullTest (fun x => (limits x).denialTriggerUSCA)⟩
def stateLobbying : Article "CA:23740" :=
  ⟨direct fullTest (fun x => ((limits x).currentExcessQuarterCents,(0 : Nat)))⟩
def excessLobbying : Article "US:4911" :=
  ⟨direct (fun q : Bool × Expense => q.1) (fun q => exciseCents q.2)⟩

theorem no_annual_excess (q : Expense)
    (h : 100*q.advocacy ≤ allowanceCents q.purpose)
    (k : 400*q.grassroots ≤ allowanceCents q.purpose) :
    exciseCents q = 0 := by simp only [exciseCents,excessQuarterCents]; omega

def meetsCeiling (grass := 37500) : Years :=
  let a : Expense := ⟨500000,110000,37500⟩
  ⟨{a with grassroots := grass},[a,a,a],true,true⟩

theorem annual_and_normal :
    exciseCents (meetsCeiling 37500).current = 312500 ∧
    !(limits (meetsCeiling 37500)).denialTriggerUSCA ∧
    (limits (meetsCeiling 37501)).denialTriggerUSCA :=
    by decide +kernel

structure CreditCounsel where
  federalClass : Nat
  tailoredIncidentalNoSeparateFee : Bool
  noPaidOrNegotiatedLoans : Bool
  noDisallowedRefusals : Bool
  reasonableWaivableFeeStateRule : Bool
  broadPublicControl : Bool
  voteExceptNonaffiliateDebtBP : Nat
  voteIncludingLendersBP : Nat
  maximumRestrictedInterestBP : Nat
  paidOrReceivedReferral : Bool
  solicitsCurrentClients : Bool
  managementFeesFromCreditors : Nat
  allRevenues : Nat
  notifiedQualification : Bool

def qualifiesCounsel2025 (z : CreditCounsel) :=
  z.tailoredIncidentalNoSeparateFee && z.noPaidOrNegotiatedLoans && z.noDisallowedRefusals &&
  z.reasonableWaivableFeeStateRule && z.broadPublicControl &&
  z.voteExceptNonaffiliateDebtBP ≤ 2000 && z.voteIncludingLendersBP ≤ 4900 &&
  z.maximumRestrictedInterestBP ≤ 3500 && !z.paidOrReceivedReferral &&
  ((z.federalClass == 3 && !z.solicitsCurrentClients &&
    2*z.managementFeesFromCreditors ≤ z.allRevenues) ||
   (z.federalClass == 4 && z.notifiedQualification))
def counseling : Article "CA:23703.7" :=
  ⟨direct (fun z : Bool × CreditCounsel => z.1) (fun z => qualifiesCounsel2025 z.2)⟩

structure HospitalCoop where
  eligibleHospitals : Nat
  onlyCentralListedServicesToThem : Bool
  cooperativeAllNetAllocatedByUseWithinEightAndHalfMonths : Bool
  anyNonpatronStock : Bool
def serviceAssociation : Article "CA:23704" :=
  ⟨direct (fun x : HospitalCoop => x.eligibleHospitals ≥ 2 &&
    x.onlyCentralListedServicesToThem &&
    x.cooperativeAllNetAllocatedByUseWithinEightAndHalfMonths && !x.anyNonpatronStock)
    (fun _ => "deemed exclusively charitable")⟩
def providers : Article "CA:23704.3" :=
  ⟨direct (fun q : Bool × Bool => q.1)
    (fun q => ("hospital participation not alone disqualifying",q.2,
      "material financial interest means private shareholder or individual"))⟩
structure Care where
  childrenAwayFromHome : Bool
  substantiallyAllEnableWork : Bool
  publicAccess : Bool
def childCare : Article "CA:23704.4" :=
  ⟨direct (fun c : Care => c.childrenAwayFromHome && c.substantiallyAllEnableWork && c.publicAccess)
    (fun _ => "educational for charitable exemption and income tax donations")⟩

structure Designation where
  inFederalSuspensionPeriod : Bool
  eachDeterminedErroneous : Bool
  overpaymentOfOrganizationCaused : Nat
  otherwiseBarred : Bool
  claimWithinYearFromLastErrorDetermination : Bool
def refundDue (z : Designation) :=
  z.eachDeterminedErroneous && z.overpaymentOfOrganizationCaused > 0 &&
    (!z.otherwiseBarred || z.claimWithinYearFromLastErrorDetermination)
def suspension : Article "CA:23703.5" :=
  ⟨direct (fun _ => true) (fun z : Designation =>
    (z.inFederalSuspensionPeriod,"during: suspend exemption, application, deduction. No tax proceeding challenge.",
      refundDue z,"credit or refund erroneous overpayment with interest"))⟩

theorem review_designations (s : Designation) (h : !s.eachDeterminedErroneous) :
    refundDue s = false := by simp_all [refundDue]

end TaxLaw.TaxExempt
