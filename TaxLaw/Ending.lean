import TaxLaw.Commencing
namespace TaxLaw.CompanyLife
open SourceReading California

structure Resume where
  taxYear : Nat
  stoppedWithoutEnding : Bool
  inactiveNextYear : Bool
  thenChapter3 : Bool
  resumes : Date
  returnDue : Date
  unmeasuredCessationTax : Nat
  taxOnRevivalYearIncome : Nat
  minimum : Nat

def dueResume (p : Resume) :=
  (if p.taxYear < 2000 then max p.minimum p.unmeasuredCessationTax else p.taxOnRevivalYearIncome,
   max p.resumes.stamp p.returnDue.stamp)
def restart : Article "CA:23281" := ⟨direct
  (fun p => p.stoppedWithoutEnding && p.inactiveNextYear && !p.thenChapter3) dueResume⟩

structure YearOfRevivor where
  p : Resume
  section23301OtherYear : Bool
  taxPrevIfActive : Option Nat
  firstCommencementDuringRevivor : Bool
  taxUnder23222Through24 : Nat

def revivedTax (y : YearOfRevivor) :=
  let old := y.p.taxYear < 2000
  let pre := y.p.minimum
  let tax := if y.p.taxYear < 1972 then y.taxUnder23222Through24
    else if old then y.taxPrevIfActive.getD (if y.firstCommencementDuringRevivor then 0
      else y.p.unmeasuredCessationTax)
    else y.p.taxOnRevivalYearIncome
  (max tax pre, if old then some pre else none)

def differentYear : Article "CA:23282" := ⟨direct (·.section23301OtherYear) revivedTax⟩

inductive Certificate where
  | certifiedDecree | dissolutionAndRequiredWindingUp | foreignWithdrawal
  | corporateLLCCancellation | other
  deriving DecidableEq

structure Ending where
  kind : Certificate
  receivedBySecretary : Date
  filedAccepted : Option Date
  timelyDesignatedFinalNoSubsequentTaxReturn : Bool
  noBusinessAfterFinalTaxYear : Bool
  finalReturn : Date
  terminal : Franchise.Period

def effective (e : Ending) := if e.kind == .other || e.kind == .corporateLLCCancellation then
     none else e.filedAccepted

def records : Article "CA:23331" := ⟨direct (fun _ => true)
  (fun e => (effective e,Statute.plusDays 21 e.receivedBySecretary,
   "Recommend certified mail with return receipt requested."))⟩

def followingWaiver (e : Ending) :=
  e.timelyDesignatedFinalNoSubsequentTaxReturn && e.noBusinessAfterFinalTaxYear &&
    (e.kind == .dissolutionAndRequiredWindingUp || e.kind == .foreignWithdrawal ||
       e.kind == .corporateLLCCancellation) &&
    e.filedAccepted.any (fun d => d.stamp < (Procedure.months e.finalReturn 12).stamp)

def earlyWithdrawal (elapsedMonths incomeMonths previousTax floorTax : Nat)
    (reorganizationOrShort23222a : Bool) : Option Rat :=
  if reorganizationOrShort23222a || incomeMonths == 0 then none
  else some (max (floorTax : Rat) (min (previousTax : Rat)
    ((elapsedMonths : Rat)*previousTax/incomeMonths)))

def finalCharge : Article "CA:23332" := ⟨direct (fun _ : Ending × Nat × Nat × Bool => true)
  (fun x => let p := x.1.terminal
    (followingWaiver x.1,if p.begins ≥ 1973 then some (Franchise.annual p : Rat)
      else earlyWithdrawal x.2.1 x.2.2.1 (Franchise.rated p p.priorBase) p.minimumNow x.2.2.2))⟩
def financialCessation : Article "CA:23332.5" := ⟨direct
  (fun p => Franchise.industry p == .financing && (p.endsTrade || p.dissolvedOrWithdrew))
  (fun p => (Franchise.annual p,Franchise.dissolution p,"Use applicable measure once."))⟩

structure UnknownRate where
  dissolvedBeforeSetting23186 : Bool
  maxCharge : Nat
  eventualCharge : Nat
  ordinaryCharge : Nat
  determination : Date

def refundAtRate : Article "CA:23333" := ⟨direct (fun p : UnknownRate => p.dissolvedBeforeSetting23186)
  (fun p => (p.maxCharge,p.maxCharge-p.eventualCharge,Statute.plusDays 30 p.determination,
    p.eventualCharge-p.ordinaryCharge,"Second installment on demand."))⟩
def finalForm : Article "CA:23335" := ⟨direct (fun final18601 : Bool => final18601)
  (fun _ => "Request for instructions. FTB supplies document requirements for FTB and SOS.")⟩

theorem return_is_insufficient (e : Ending) (missing : e.filedAccepted = none) :
    followingWaiver e = false ∧ effective e = none := by simp [followingWaiver,effective,missing]

-- This is the railroad consolidated return provision. It does
-- not establish §25101 combined reporting. For both snapshots,
-- count eligible stock directly and omit limited preferred
-- nonvoting stock solely for the ownership computations.
structure Subsidiary where
  eligibleStock : Nat
  groupOwnedDirectly : Nat
  parentOwnedDirectly : Nat
  railOrRentsForRail : Bool
  holdsRailNoOtherTrade : Bool

def coveredRail (s : Subsidiary) :=
  0 < s.eligibleStock && s.groupOwnedDirectly ≤ s.eligibleStock &&
    s.parentOwnedDirectly ≤ s.groupOwnedDirectly && 5*s.groupOwnedDirectly ≥ 4*s.eligibleStock &&
    (s.railOrRentsForRail || s.holdsRailNoOtherTrade)

def railGroup (all : List Subsidiary) :=
  all.all coveredRail && all.any (fun c => 5*c.parentOwnedDirectly ≥ 4*c.eligibleStock)

structure Railroad where
  connectedChainsWithSameParent : Bool
  periodsOfIncome : List (List Subsidiary)
  day16OfMonthAfterClose : List Subsidiary
  filesAsGroup : Bool
  parentIsCarrier : Bool
  parentFromAffiliatedCarriers : Int
  otherParentIncome : Int
  subsidiaryIncomeWhileAffiliated : List Int

def affiliated (x : Railroad) :=
  x.connectedChainsWithSameParent && !x.periodsOfIncome.isEmpty && x.periodsOfIncome.all railGroup &&
    railGroup x.day16OfMonthAfterClose

def consolidated (x : Railroad) :=
  x.parentFromAffiliatedCarriers + (if x.parentIsCarrier then x.otherParentIncome else 0) +
    x.subsidiaryIncomeWhileAffiliated.sum

def railDefinition : Article "CA:23361" := ⟨direct (fun _ => true) affiliated⟩
def railReturn : Article "CA:23362" := ⟨direct affiliated (fun x =>
  (x.filesAsGroup,if x.filesAsGroup then some (consolidated x) else none,
   "Filing constitutes all members' consent to existing regulations."))⟩
def railRegulations : Article "CA:23363" := ⟨direct (fun r => affiliated r && r.filesAsGroup)
  (fun _ => "FTB prescribes necessary proper-income regulations for group and members, including after affiliation.")⟩

structure SubsidiaryClaim where
  wholeTax : Nat
  wholeDeficiency : Nat
  allocableDeficiency : Nat
  disposedForFairValue : Bool
  saleBeforeAssessment : Bool
  ftbFoundGroupUncollectible : Bool

def several (p : SubsidiaryClaim) :=
  (p.wholeTax,if p.disposedForFairValue && p.saleBeforeAssessment
    then min p.wholeDeficiency p.allocableDeficiency else p.wholeDeficiency,
    !p.disposedForFairValue || p.ftbFoundGroupUncollectible)

def railUnit : Article "CA:23364" := ⟨direct (fun p : Railroad × SubsidiaryClaim =>
  affiliated p.1 && p.1.filesAsGroup) (fun p => (consolidated p.1,several p.2))⟩
def railCommences : Article "CA:23364a" := ⟨direct
  (fun p : Railroad × Date => affiliated p.1 && p.1.filesAsGroup && p.2.stamp > 19370827)
  (fun _ => "§23151.1(a),(b) for member's first commencement year. Reconcile historical periods.")⟩

theorem wait_for_group (p : SubsidiaryClaim) (sold : p.disposedForFairValue = true)
    (unknown : p.ftbFoundGroupUncollectible = false) : (several p).2.2 = false := by
  simp [several,sold,unknown]

end TaxLaw.CompanyLife
