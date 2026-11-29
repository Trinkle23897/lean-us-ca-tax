import TaxLaw.CompanyPlan
namespace TaxLaw.Advance
open SourceReading Payments Lean
open California (Date)

-- Include §511 or §§1/4940 taxes treated as §11, and §881
-- only if foreign and subject to §11, §1201(a) or subchapter L.
structure TaxBase where
  regular11OrL : Nat
  foreign881IfRequired : Nat
  speciallyTreatedAs11 : Nat
  amt55 : Nat
  beat59A : Nat
  international887 : Nat
  creditsPartIV : Nat

def amount (b : TaxBase) (quick : Bool) :=
  (b.regular11OrL+b.amt55+b.beat59A+
    if quick then 0 else b.foreign881IfRequired+b.speciallyTreatedAs11+b.international887)-b.creditsPartIV

def priorS (currentBuiltIn1374AndRecapture1371d2 currentPassive1375 : Nat)
    (priorPassiveOnFiled12MonthReturn : Option Nat) :=
  ordinary false (currentBuiltIn1374AndRecapture1371d2 +
    min currentPassive1375 (priorPassiveOnFiled12MonthReturn.getD currentPassive1375)) 0

def dueMonths (k : Entity) : Four := ⟨if k == .privateFoundation then 5 else 4,6,9,12⟩

-- The election covers allocable credits as well as income.
-- Returns an exact annual numerator in hundredths, to spread ratably.
def subpartF (election : Bool) (quarter : Fin 4)
    (firstDayAttributedBps priorItem twoYearsAgoItem : Nat) : Option Nat :=
  if election then some ((if firstDayAttributedBps > 5000 then 115 else 100)*
     (if quarter.val < 2 then twoYearsAgoItem else priorItem)) else none

theorem switch_year :
    subpartF true 1 5000 100 80 = some 8000 ∧ subpartF true 2 5001 100 80 = some 11500 ∧
    months false .privateFoundation .second true = none := by decide +kernel

inductive Test6655 where
  | base (b : TaxBase)
  | regular (prior : Past) (annual : Nat)
  | sCorporation (currentTaxes currentPassive : Nat) (priorPassive : Option Nat)
  | calendar (full : Bool) (kind : Entity) (p : Periods) (timely : Bool)
  | income (plan : Four) (k : Fin 4) (already : Nat) (annual seasonal : Option Nat)
  | seasonal (tax : Rat → Rat) (facts : Seasonal)
  | international (elected : Bool) (k : Fin 4) (control prior older : Nat)
  | reit (ownerBps topFiveBps : Nat)
  | allocate (old now paid : Nat)
  | penalize (annualShownOrActual : Nat) (establishedShortfalls : List Tranche)
  | earlyAdjustment (q : Quick) (released cutoff : Date)

inductive Advice where
  | taxes (estimated quickRefund : Nat)
  | installments (payments : Four)
  | timing (dueOn15th : Four) (endsOn15thMonthAfterClose : Nat) (annualize : Option Four)
      (exemptMayElectFirstOptionPerInstallment : Bool)
  | regulationsForShortPeriod
  | amountCents (n : Nat)
  | conditionalSeasonal (r : Option Rat)
  | likePartnershipUnlessElected (hundredths : Option Nat)
  | treatedLikePartnership (yes : Bool)
  | routed (r : Allocation)

def federalQuery : Test6655 → Advice
  | .base b => .taxes (amount b false) (amount b true)
  | .regular p n => .installments (regularPlan false p n 0)
  | .sCorporation b p prior => .installments (priorS b p prior)
  | .calendar full k p timely => if !full then .regulationsForShortPeriod else
     .timing (dueMonths k) (closingMonth false k) (months false k p timely) (charity k)
  | .income plan k old a s => .amountCents (alternative plan k old a s)
  | .seasonal tax x => .conditionalSeasonal (seasonal tax x)
  | .international vote k b p r => .likePartnershipUnlessElected (subpartF vote k b p r)
  | .reit b f => .treatedLikePartnership (similarToPartnership b f)
  | .allocate old now paid => .routed (route false old now paid)
  | .penalize n periods => .amountCents (if n < 500 then 0 else penaltyCents false periods)
  | .earlyAdjustment q start stop => .amountCents
      (penaltyCents false [⟨100*excessive q q.adjustmentAfterExamination,start,none,stop⟩])

def corporateEstimates : Article "US:6655" :=
  ⟨direct (fun _ => true) (fun p => (federalQuery p,
   "Calendar month numbers relative to start. Annualize taxable, §56A adjusted FS and §59A modified income, UBTI, foundation investment income or relevant S gains. Secretary must regulate. Seasonal override possible under regulations."))⟩

def bank : Article "CA:19021" :=
  ⟨direct (fun p : Bool × Nat × Nat × Nat × Nat => p.1) (fun (_,net,ordinaryBps,propertyBps,floor) =>
    (max (10000*floor) (net*(ordinaryBps+propertyBps)), "Units 1/10000 dollar. Due day 15 of third month after prior close."))⟩

structure StateBase where
  companyOr23731 : Bool
  part11ExcludingSubs : Nat
  taxOnSubs23800_5 : List Nat
  minimumIfArticle2 : Nat

def estimatedState (s : StateBase) := max s.minimumIfArticle2 s.part11ExcludingSubs + s.taxOnSubs23800_5.sum
def stateBase : Article "CA:19023" := ⟨direct StateBase.companyOr23731 estimatedState⟩

def phase (month : Nat) : Option Nat :=
  if month = 0 then none else if month ≤ 3 then some 4 else if month ≤ 5 then some 6
  else if month ≤ 8 then some 9 else if month ≤ 11 then some 12 else none

def stateDates (n m subs month : Nat) : Option Four :=
  if n ≤ m then some ⟨100*n,0,0,0⟩
  else (phase month).map (fun first => if first = 4 then ordinary true n (m+subs)
     else if first = 6 then ⟨0,60*n,0,40*n⟩
     else if first = 9 then ⟨0,0,70*n,30*n⟩ else ⟨0,0,0,100*n⟩)

theorem late_start (n m : Nat) (h : m < n) : stateDates n m 0 6 = some ⟨0,0,70*n,30*n⟩ := by
  simp [stateDates,phase,Nat.not_le.mpr h]

structure CalendarCA where
  estimated : Nat
  minimum : Nat
  subsidiariesThroughMonth3 : Nat
  firstMonth : Nat
  laterSubs : List (Nat × Nat)

def calendar (q : CalendarCA) :=
  (stateDates q.estimated q.minimum q.subsidiariesThroughMonth3 q.firstMonth,
   q.laterSubs.map (fun (month,tax) => (phase month,tax)),
   "Day 15. Later subsidiaries set separate minimums for next installment. Final-month onset, amendments or short periods require further rules.")

def caCalendar : Article "CA:19025" := ⟨direct (fun _ => true) calendar⟩

structure Revision where
  alreadyPaidOne19025b : Bool
  formerlyRequired : Int
  wouldHaveBeenRequired : Int
  wouldBeRemaining : List Int

-- Exact signed numerator and divisor, before rounding.
def revised (r : Revision) :=
  let count := r.wouldBeRemaining.length
  r.wouldBeRemaining.map fun x => (x*count + r.wouldHaveBeenRequired-r.formerlyRequired,count)

def revise : Article "CA:19026" := ⟨direct Revision.alreadyPaidOne19025b revised⟩
def shortened (penalty : Bool) :=
  direct (fun m : Nat => m < 12) (fun _ => if penalty then
    "Apply §§19142–19151 per FTB regulations" else "Apply this article per FTB regulations")
def shortPlan : Article "CA:19027" := ⟨shortened false⟩
def shortRisk : Article "CA:19150" := ⟨shortened true⟩

def exception47 (cumulativePaid minimumBasedOnPrior : Nat)
    (usingAnnualized : Option Nat) (sufficient18662 : Bool) :=
  sufficient18662 || cumulativePaid ≥ minimumBasedOnPrior ||
    usingAnnualized.any (fun n => cumulativePaid ≥ n)

inductive StateException where
  | regular (prior : Past) (annual floor : Nat)
  | period (kind : Entity) (choice : Periods) (timely : Bool)
  | annualize (netOrAMTIOrUBTI : Int) (monthCount : Nat)
  | withholding (tax withheld net itemsWithheld : Nat) (minimumAndSubsTimely : Bool)
  | threshold (paid prior : Nat) (annualized : Option Nat) (withheldEnough : Bool)
  | reit (ownerBps fiveBps : Nat)

inductive ExceptionReply where
  | targets (cents : Four)
  | periods (q : Option Four)
  | amount (q : Option Rat)
  | exception (met : Bool)
  | reportAsPartnership (yes : Bool)

def stateException : StateException → ExceptionReply
  | .regular p n m => .targets (regularPlan true p n m)
  | .period k p date => .periods (months true k p date)
  | .annualize n k => .amount (if k = 0 then none else some (12*(n:Rat)/k))
  | .withholding tax held net items floor => .exception (held ≥ tax || (items ≥ net && floor))
  | .threshold paid prior ann h => .exception (exception47 paid prior ann h)
  | .reit b f => .reportAsPartnership (similarToPartnership b f)

def alternatives : Article "CA:19147" :=
  ⟨direct (fun _ => true) stateException⟩

def seasons : Article "CA:19148" := ⟨direct (fun _ => true)
  (fun p : (Rat → Rat) × Seasonal × Rat => (seasonal p.1 p.2.1).map (fun target =>
     (target,decide (p.2.2 ≥ target),"Base period may change under FTB regulations.")))⟩

structure PenaltyCA where
  part11 : Bool
  excepted19147or48 : Bool
  imposedOnOrAfter20050101 : Bool
  increaseCreatedByNewChapteredAndOperativeLaw : Nat
  piece : Tranche

def netRisk (x : PenaltyCA) :=
  let relief := if x.imposedOnOrAfter20050101 then x.increaseCreatedByNewChapteredAndOperativeLaw else 0
  if x.excepted19147or48 then 0 else x.piece.amountCents-relief

def risk : Article "CA:19142" :=
  ⟨direct PenaltyCA.part11 (fun x => (netRisk x,penaltyCents true [{x.piece with amountCents := netRisk x}]))⟩

def underpayment : Article "CA:19144" := ⟨direct (fun _ => true)
  (fun p : Nat × Nat × Nat =>
   (if p.1 < 1998 then 95 else 100,p.2.1-p.2.2,
    "Installment based on indicated percent of shown or actual tax, less timely payment."))⟩

def period : Article "CA:19145" := ⟨direct (fun _ => true)
  (fun p : Bool × Nat × Nat × Nat × Tranche =>
    let (charitable,overdue,now,paid,tranche) := p
    (if charitable then 5 else 3,route true overdue now paid,
     min (tranche.paid.getD tranche.cutoff).stamp tranche.cutoff.stamp))⟩

def flat : Article "CA:19149" := ⟨direct (fun p : Bool × Past × Nat × Nat =>
  p.1 && !large true p.2.1) (fun p => p.2.2.1+p.2.2.2)⟩

def retroactive : Article "CA:19151" :=
  ⟨direct (fun p : Bool × Bool => p.1 && !p.2)
     (fun _ => "No penalty on retroactive §23731 revocation without notice. IRS denial/revocation normally gives notice.")⟩

theorem annual_law (p : PenaltyCA) (effective : p.imposedOnOrAfter20050101) :
    netRisk p + min p.increaseCreatedByNewChapteredAndOperativeLaw p.piece.amountCents ≤
       p.piece.amountCents := by simp [netRisk,effective]; split <;> omega

end TaxLaw.Advance
