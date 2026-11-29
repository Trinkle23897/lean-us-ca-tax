import TaxLaw.LicensedPayrollAndPool
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives
open California (Date)

/-- One uniform-pay block worked during 2025. Only hours under an
    unexpired provider certificate are entered. A block which straddles
    an anniversary must be divided before evaluation. -/
structure ServiceBlock where
  job : Worker
  issued : Date
  firstDay : Date
  lastDay : Date
  continuumOrConnectedProvider : Bool
  copyOnRequest : Bool
  deriving Repr,ToJson,FromJson

def documented (x : ServiceBlock) :=
   checkDates x.job && x.issued.valid && x.firstDay.valid2025 && x.lastDay.valid2025 &&
   x.firstDay.stamp≤x.lastDay.stamp && x.issued.stamp≤x.firstDay.stamp &&
   x.job.startOrRecertified.stamp≤x.firstDay.stamp && x.issued.stamp≤x.job.reserved.stamp &&
   (!x.job.renewedAfterPriorReservation || x.job.startOrRecertified.stamp==x.issued.stamp) &&
   x.lastDay.stamp<x.issued.stamp+10000 && (x.issued.month != 2 || x.issued.day != 29)

def attended (x : ServiceBlock) : Nat :=
   if hhtcQualified x.job && x.continuumOrConnectedProvider && x.copyOnRequest
   then x.job.actualHours else 0

def EligibleHours (x : ServiceBlock) : Prop :=
   let k := x.job
   let r := civilDay k.startOrRecertified
   let s := civilDay k.homelessOrServed
   let t := civilDay k.reserved
   x.continuumOrConnectedProvider ∧ x.copyOnRequest ∧ checkDates k ∧
   k.withholdingCertificateAndAllocation ∧ 5*k.hourlyWageCents≥6*1650 ∧
   s≤r ∧ r≤s+180 ∧ r≤t ∧
      (t≤r+30 ∨ (k.renewedAfterPriorReservation ∧ t≤r+60))

def workHours (x : ServiceBlock) := if documented x then some (attended x) else none

theorem hours_on_record (x : ServiceBlock) (v : Nat) :
    workHours x=some v ↔ documented x ∧
     ((EligibleHours x ∧ v=x.job.actualHours) ∨ (¬EligibleHours x ∧ v=0)) := by
   have eq : (hhtcQualified x.job && x.continuumOrConnectedProvider && x.copyOnRequest) ↔
         EligibleHours x := by
     simp [hhtcQualified,EligibleHours];grind
   unfold workHours attended
   split <;> simp_all <;> grind

def chronological : List ServiceBlock → Bool
  | [] | [_] => true
  | a::b::rest => a.lastDay.stamp<b.firstDay.stamp && chronological (b::rest)

def eligibleEmployee (p : List ServiceBlock) := p.all documented && chronological p
def actualCredit (p : List ServiceBlock) := hhtcAmount (p.map attended).sum

structure HiringYear where
  perPerson : List (List ServiceBlock)
  peopleAndPeriodsReconciled : Bool
  unallocatedPriorYear : Nat
  otherReservations : Nat
  ownApproved : Nat
  capacity : Nat
  deriving Repr,ToJson,FromJson

def paidOnHire (q : HiringYear) : Option (Staff × Posting) :=
  let amounts := q.perPerson.map actualCredit
  let n := min 30000 amounts.sum
  if !q.peopleAndPeriodsReconciled || !q.perPerson.all eligibleEmployee ||
     q.otherReservations+q.ownApproved>30000000+q.unallocatedPriorYear ||
     q.ownApproved<n then none
  else
     let a := grant n (some 3) n
     some (⟨amounts,a⟩,post a q.capacity 0)

theorem add_hours_before_tiers (q : HiringYear) (v : Staff × Posting) :
    paidOnHire q=some v ↔
     let amounts := q.perPerson.map (fun p => hhtcAmount (p.map attended).sum)
     let n := min amounts.sum 30000
     q.peopleAndPeriodsReconciled ∧ (∀ person ∈ q.perPerson, eligibleEmployee person) ∧
     q.otherReservations+q.ownApproved≤30000000+q.unallocatedPriorYear ∧ n≤q.ownApproved ∧
     v=(⟨amounts,grant n (some 3) n⟩,⟨min q.capacity n,n-q.capacity,0⟩) := by
   unfold paidOnHire actualCredit
   simp [post,grant,Nat.min_comm];grind

def jobBlock (renew : Bool) (distance : Nat) : ServiceBlock :=
   let start : Date := if renew then ⟨2025,7,1⟩ else ⟨2024,7,1⟩
   let job := Worker.mk renew start start (California.Statute.plusDays distance start) true 1980 300
   ⟨job,start,if renew then start else ⟨2025,1,1⟩,if renew then ⟨2025,12,31⟩ else ⟨2025,6,30⟩,true,true⟩

def oneWorker (distance : Nat) : HiringYear :=
  ⟨[[jobBlock false 30,jobBlock true distance]],true,2500,30000000,2500,1000⟩

theorem same_worker_crosses_floor :
    (paidOnHire (oneWorker 60)).map (·.1.awarded.earned)=some 2500 ∧
    (paidOnHire (oneWorker 61)).map (·.1.awarded.earned)=some 0 := by decide +kernel
end TaxLaw.StateCreditLaw
