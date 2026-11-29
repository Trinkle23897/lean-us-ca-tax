import TaxLaw.LicensedEmployers

namespace TaxLaw.Incentives
open SourceReading Lean
open California (Date)

structure Venture where
  prisonJointVenture : Bool
  wagesPerPrisoner : List Nat

def annualJointReport (v : Venture) :=
  (DRD.ratio 1 10 v.wagesPerPrisoner.sum, "CorrectionsTransmitsAnnualListWithFederalIDs")
def prison : Article "CA:17053.6" := ⟨direct Venture.prisonJointVenture annualJointReport⟩
def prisonCompany : Article "CA:23624" := ⟨prison.rule⟩

structure Targeted where
  began : Date
  certifiedUnder328 : Bool
  dayReceivedOrRequestedInWriting : Nat -- 0 before hire, 1 first workday
  preliminaryByFirstDay : Bool
  personalFamilyTrustOrDependent : Bool
  relatedOrDependentOfOverHalfValueOwner : Bool
  priorUncertifiedOrOptedOut : Bool
  -- First 24 months only, through receipt of revocation notice, without
  -- labor-dispute pay or supplied labor lacking a positive expected margin.
  netWagesWithPredecessor : Nat
  previouslyAllowed : Nat

def jobEligible (company : Bool) (e : Targeted) :=
  e.began.valid && e.began.stamp ≤ 19931231 && e.certifiedUnder328 &&
    e.dayReceivedOrRequestedInWriting ≤ (if e.preliminaryByFirstDay then 5 else 1) &&
    !e.priorUncertifiedOrOptedOut &&
    !(if company then e.relatedOrDependentOfOverHalfValueOwner else e.personalFamilyTrustOrDependent)
def jobs (e : Targeted) :=
  min (600-e.previouslyAllowed) (DRD.ratio 1 10 (min 3000 e.netWagesWithPredecessor))
def oldGroup : Article "CA:17053.7" := ⟨direct (jobEligible false) jobs⟩
def groupEmployment : Article "CA:23621" := ⟨direct (jobEligible true) jobs⟩

theorem closed_jobs (c : Bool) (e : Targeted) (h : 19931231 < e.began.stamp) :
    jobEligible c e = false := by simp [jobEligible, show ¬e.began.stamp ≤ 19931231 by omega]

structure Member where
  year : Nat
  exemptRepresentationDemocraticIndependent : Bool
  representedPayingDues : Bool
  wagesWithheldOrQualifyingCareServices : Bool
  paid : Nat
  /-- Missing budget facts are distinct from verified absence (both zero). -/
  annualFactorBPAndBudgetedCap : Option (Nat × Nat)
  indexedMax : Nat
  liability : Nat
  otherDue : Nat
  appropriated : Bool

def eligibleMember (x : Member) :=
  2024 ≤ x.year && x.exemptRepresentationDemocraticIndependent &&
    x.representedPayingDues && x.wagesWithheldOrQualifyingCareServices
def dues (x : Member) : Option (Nat × Nat × Nat × Nat) := do
  let (bp,n) ← x.annualFactorBPAndBudgetedCap
  if n > x.indexedMax then none else
    let a := max (DRD.ratio bp 10000 x.paid) (min x.paid n)
    let b := a-x.liability
    let refund := b-x.otherDue
    some (min a x.liability, min b x.otherDue,
      if x.appropriated then refund else 0, if x.appropriated then 0 else refund)
def duesMember : Article "CA:17053.75" := ⟨direct eligibleMember dues⟩

structure DisabilityInsurance where
  entitlementUnderUIC1176 : Nat
  taxAfterOther : Nat
  deniedByFTB : Bool
  protestedUnderUIC1176_5 : Bool
inductive RefundDecision where
  | offsetAndRefund (credit cash : Nat)
  | notifyFinal | notifyAndProtestAtEDD
  deriving DecidableEq
def approvedRefund (q : DisabilityInsurance) :=
  RefundDecision.offsetAndRefund (min q.entitlementUnderUIC1176 q.taxAfterOther)
    (q.entitlementUnderUIC1176-q.taxAfterOther)
def denial (q : DisabilityInsurance) :=
  if q.protestedUnderUIC1176_5 then RefundDecision.notifyAndProtestAtEDD else .notifyFinal
def disabilityOverpayment : Article "CA:17061" :=
  ⟨checked (fun _ => true) DisabilityInsurance.deniedByFTB approvedRefund denial
    (fun x => if x.deniedByFTB then denial x else approvedRefund x) (fun _ _ => rfl)⟩

theorem refund_conservation (amount remaining : Nat) :
    min amount remaining + (amount-remaining) = amount := by omega

/-- One eligible certification period per distinct employee. Work hours
    are the 2025 hours under an unexpired, provider-validated certificate. -/
structure Worker where
  renewedAfterPriorReservation : Bool
  startOrRecertified : Date
  homelessOrServed : Date
  reserved : Date
  withholdingCertificateAndAllocation : Bool
  hourlyWageCents : Nat
  actualHours : Nat
  deriving Repr, FromJson, ToJson

def checkDates (x : Worker) :=
  x.startOrRecertified.valid && x.homelessOrServed.valid && x.reserved.valid &&
    x.startOrRecertified.stamp ≤ 20251231
def hhtcQualified (x : Worker) :=
  let day := civilDay x.startOrRecertified
  let deadline := day+(if x.renewedAfterPriorReservation then 60 else 30)
  let support := civilDay x.homelessOrServed
  checkDates x && x.withholdingCertificateAndAllocation && 1980 ≤ x.hourlyWageCents &&
    support ≤ day && day ≤ support+180 && day ≤ civilDay x.reserved && civilDay x.reserved ≤ deadline

def hhtcAmount (hours : Nat) := min 4 (hours/500) * 2500
def hhtc (x : Worker) := if hhtcQualified x then hhtcAmount x.actualHours else 0

structure Hires where
  people : List Worker
  actualHours2025WhileCertifiedAndNoDuplicates : Bool
  deriving Repr, FromJson, ToJson

def confirmedHires (q : Hires) := q.actualHours2025WhileCertifiedAndNoDuplicates && q.people.all checkDates
def hiredGrant (q : Hires) :=
  let a := min 30000 (q.people.map hhtc).sum
  grant a (some 3) a

def hired : Article "CA:17053.80" := ⟨direct confirmedHires hiredGrant⟩
def hiredByCompany : Article "CA:23629" := ⟨hired.rule⟩

theorem statutory_tiers (h : Nat) :
    hhtcAmount h = (if h < 500 then 0 else if h < 1000 then 2500 else
      if h < 1500 then 5000 else if h < 2000 then 7500 else 10000) := by
  unfold hhtcAmount
  repeat' split
  all_goals omega

structure Staff where
  beforeCapByWorker : List Nat
  awarded : Allowed
  deriving Repr, DecidableEq, ToJson

def homeless (q : Hires) : Except String Staff := do
  if !confirmedHires q then throw "Check 2025 distinct personnel, certification periods, eligible wages, hours and allocation"
  return ⟨q.people.map hhtc,hiredGrant q⟩

def recruitment (renewed : Bool) (delay : Nat) : Hires :=
  let start := Date.mk 2025 1 1
  let people := [499,500,1000,1500,2000,2100].map (fun n =>
    Worker.mk renewed start ⟨2024,7,5⟩ (California.Statute.plusDays delay start) true 1980 n)
  ⟨people,true⟩

theorem different_deadlines :
    (hiredGrant (recruitment false 30)).earned = 30000 ∧
    (hiredGrant (recruitment false 31)).earned = 0 ∧
    (hiredGrant (recruitment true 60)).earned = 30000 ∧
    (hiredGrant (recruitment true 61)).earned = 0 := by decide +kernel

end TaxLaw.Incentives
