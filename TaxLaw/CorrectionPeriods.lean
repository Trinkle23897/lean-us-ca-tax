import TaxLaw.FinancialInstitutions

namespace TaxLaw.CharityDuty
open Lean SourceReading

inductive Event where
  | selfDeal | undistributed | excessBusiness | jeopardy | foundationSpent
  | lungDeal | lungSpent | political | excessBenefit | sponsor | advisory
  | fundingPlan | planActivity
  deriving Repr, DecidableEq, ToJson, FromJson

def sectionNo : Event → Nat
  | .selfDeal => 4941 | .undistributed => 4942 | .excessBusiness => 4943
  | .jeopardy => 4944 | .foundationSpent => 4945 | .lungDeal => 4951 | .lungSpent => 4952
  | .political => 4955 | .excessBenefit => 4958 | .sponsor => 4966 | .advisory => 4967
  | .fundingPlan => 4971 | .planActivity => 4975
def hasSecond (e : Event) := e != .sponsor && e != .advisory
def qualifiedFirst : Event → Bool
  | .selfDeal | .lungDeal | .lungSpent | .fundingPlan | .planActivity => false
  | _ => true

structure Remedy where
  -- All elapsed days run from the event as determined by §4963(e)(2).
  secondNoticedAfter : Option Nat
  extensionDays6213AndApproved : Nat
  completeLegalCorrectionAfter : Option Nat
  secretaryAcceptedNoWillfulNeglectAndReasonableCause : Bool
  secretaryAcceptedNotWillfulAndFlagrant : Bool
  deriving Repr, ToJson, FromJson

def endDay (r : Remedy) :=
  r.secondNoticedAfter.map (fun n => n+90+r.extensionDays6213AndApproved)
def inWindow (r : Remedy) :=
  r.completeLegalCorrectionAfter.any (fun t => (endDay r).all (t ≤ ·))
def dischargeFirst (e : Event) (r : Remedy) :=
  qualifiedFirst e && inWindow r &&
    (if e == .political then r.secretaryAcceptedNotWillfulAndFlagrant
     else r.secretaryAcceptedNoWillfulNeglectAndReasonableCause)
def dischargeSecond (e : Event) (r : Remedy) := hasSecond e && inWindow r

inductive Process where
  | proposed | assessed | collected
  deriving Repr, ToJson, FromJson
inductive Resolution where
  | noReliefUnderRule | noAssessment | abate | creditOrRefund
  deriving DecidableEq, Repr, ToJson
def disposition (waive : Bool) (stage : Process) :=
  if !waive then Resolution.noReliefUnderRule else
    match stage with
    | .proposed => .noAssessment
    | .assessed => .abate
    | .collected => .creditOrRefund

structure Relief where
  kind : Event
  remedy : Remedy
  status : Process
def relief1 (s : Relief) := disposition (dischargeFirst s.kind s.remedy) s.status
def relief2 (s : Relief) := disposition (dischargeSecond s.kind s.remedy) s.status
def laterCorrection : Article "US:4961" :=
  ⟨direct (fun p => hasSecond p.kind) relief2⟩
def initialCorrection : Article "US:4962" :=
  ⟨direct (fun p => qualifiedFirst p.kind) relief1⟩
def timeAndScope : Article "US:4963" :=
  ⟨direct (fun _ => true) (fun s : Relief =>
      (sectionNo s.kind,hasSecond s.kind,endDay s.remedy,inWindow s.remedy))⟩

theorem self_deal_unwaived (r : Remedy) : dischargeFirst .selfDeal r = false := rfl
theorem remedy_at_close (r : Remedy) (day : Nat)
    (finalDay : endDay r = some day) (corrected : r.completeLegalCorrectionAfter = some day) :
    inWindow r := by simp [inWindow,corrected,finalDay]
theorem collected_second (e : Event) (h : hasSecond e) (r : Remedy) (t : inWindow r) :
    relief2 ⟨e,r,.collected⟩ = .creditOrRefund := by simp [relief2,disposition,dischargeSecond,h,t]

structure Levy where
  -- Rates in basis points. Caps in whole dollars across all liable
  -- managers per event; none is an uncapped amount.
  annual : Bool
  first : Nat
  second : Nat
  firstManager : Nat
  secondManager : Nat
  capFirst : Option Nat
  capSecond : Option Nat
  individualFirst : Bool

def scale : Event → Option Levy
  | .selfDeal => some ⟨true,1000,20000,500,5000,some 20000,some 20000,true⟩
  | .undistributed => some ⟨true,3000,10000,0,0,none,none,false⟩
  | .excessBusiness => some ⟨true,1000,20000,0,0,none,none,false⟩
  | .jeopardy => some ⟨true,1000,2500,1000,500,some 10000,some 20000,false⟩
  | .foundationSpent => some ⟨false,2000,10000,500,5000,some 10000,some 20000,false⟩
  | .lungDeal => some ⟨true,1000,10000,250,5000,none,none,true⟩
  | .lungSpent => some ⟨false,1000,10000,250,5000,none,none,false⟩
  | .political => some ⟨false,1000,10000,250,5000,some 5000,some 10000,false⟩
  | .excessBenefit => some ⟨false,2500,20000,1000,0,some 20000,none,true⟩
  | _ => none
def chargeCents (baseDollars bp : Nat) := DRD.ratio bp 100 baseDollars

def capped (limit : Option Nat) (dueCents : Nat) :=
  match limit with
  | none => dueCents
  | some maximum => min dueCents (maximum*100)

structure Taxable where
  event : Event
  initialAmountEachRequiredPeriod : List Nat
  additionalAmountAtClose : Nat
  remainedUncorrectedAtTaxablePeriodEnd : Bool
  managerKnewAndParticipated : Bool
  managerNonWillfulAndReasonable : Bool
  managerRefused : Bool
  remedy : Remedy
  status : Process
  eventAndDistinctPeriodsEstablished : Bool
  deriving Repr, ToJson, FromJson

structure Charges where
  liableIndividualRatherThanEntity : Bool
  firstCents : Nat
  secondCents : Nat
  firstManagersCents : Nat
  secondManagersCents : Nat
  correctedInWindow : Bool
  firstRelief : Resolution
  secondRelief : Resolution
  principalRemainingCents : Nat
  managersRemainingCents : Nat
  deriving Repr, ToJson, DecidableEq

def taxes (k : Levy) (x : Taxable) : Charges :=
  let initial := x.initialAmountEachRequiredPeriod.sum
  let second := if x.remainedUncorrectedAtTaxablePeriodEnd then x.additionalAmountAtClose else 0
  let lower := chargeCents initial k.first
  let upper := chargeCents second k.second
  let m := if x.managerKnewAndParticipated && !x.managerNonWillfulAndReasonable then
    capped k.capFirst (chargeCents initial k.firstManager) else 0
  let n := if x.managerRefused then capped k.capSecond (chargeCents second k.secondManager) else 0
  let first := dischargeFirst x.event x.remedy
  let last := dischargeSecond x.event x.remedy
  let remains := fun u v : Nat => (if first then 0 else u)+(if last then 0 else v)
  ⟨k.individualFirst,lower,upper,m,n,inWindow x.remedy,
    disposition first x.status,disposition last x.status,remains lower upper,remains m n⟩

def admissible (p : Taxable) :=
  p.eventAndDistinctPeriodsEstablished && !p.initialAmountEachRequiredPeriod.isEmpty &&
  (scale p.event).any (fun k => k.annual || p.initialAmountEachRequiredPeriod.length == 1)
def collect (p : Taxable) : Except String Charges := do
  let some k := scale p.event | throw "This case requires a separate benefit or plan tax computation"
  if !admissible p then throw "Establish taxable event, covered annual periods, extension, full correction and each person's grounds."
  return taxes k p
def assessedCase (e : Event) :=
  direct (fun p => p.event == e && admissible p) (fun p => (collect p).toOption)

def blackLungSelf : Article "US:4951" := ⟨assessedCase .lungDeal⟩
def blackLungCost : Article "US:4952" := ⟨assessedCase .lungSpent⟩

structure CoalContributions where
  current : Nat
  allowable : Nat
  maximum : Nat
  priorExcess : Nat
  priorReturned : Nat
def excessCoal (x : CoalContributions) :=
  (x.current-x.allowable)+(x.priorExcess-(x.maximum-x.current)-x.priorReturned)
def excessPaid : Article "US:4953" :=
  ⟨direct (fun q : CoalContributions => q.allowable ≤ q.maximum)
    (fun s => (excessCoal s,chargeCents (excessCoal s) 500))⟩

def fixed (k : Event) (corrected : Nat) : Taxable :=
  ⟨k,[500000],500000,true,true,false,true,⟨some 25,90,some corrected,true,true⟩,.assessed,true⟩

theorem two_kinds_of_relief :
    let owed := fun t => (collect t).toOption.map Charges.principalRemainingCents
    owed (fixed .selfDeal 205) = some 5000000 ∧
    owed (fixed .selfDeal 206) = some 105000000 ∧
    owed (fixed .foundationSpent 205) = some 0 ∧
    owed (fixed .lungSpent 205) = some 5000000 := by decide +kernel
end TaxLaw.CharityDuty
