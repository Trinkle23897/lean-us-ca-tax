import TaxLaw.Franchise

namespace TaxLaw.Franchise
open California SourceReading

structure Military where
  soleOwnerActiveDeploymentUnderCombatOrDomesticDefenseOrder : Bool
  trainingOrProcessingOnly : Bool
  permanentStationChange : Bool
  totalCAIncome : Nat
  net24341 : Int
  stopped : Bool

def deployment (year : Nat) (m : Military) :=
  2020 ≤ year && year < 2030 && m.soleOwnerActiveDeploymentUnderCombatOrDomesticDefenseOrder &&
    !m.trainingOrProcessingOnly && !m.permanentStationChange && m.totalCAIncome ≤ 250000 &&
    (m.net24341 < 0 || m.stopped)

theorem no_loss_at_zero (m : Military) (n : m.net24341 = 0) (o : m.stopped = false) (year : Nat) :
    deployment year m = false := by simp [deployment,n,o]

inductive FormedFor where
  | ordinary
  | gold (inactiveNoMiningSince1950 : Bool)
  | quicksilver (inactiveNoMiningSince1971 : Bool) (inactiveMonths : Nat)

def minor : FormedFor → Bool
  | .ordinary => false
  | .gold ok => ok
  | .quicksilver ok months => ok || 24 ≤ months

structure Special where
  otherwiseExempt : Bool
  creditUnion : Bool
  coopPost1993FirstCertifiedTaxableYear : Option Nat
  excludedFromFirstYearUnderF2 : Bool
  businessWhenFormed : FormedFor
  military : Option Military
  oldDomesticDissolutionBeforeYearNeverResumed : Bool

-- Day counts and effective termination (later of statutory
-- withdrawal/dissolution or actual cessation) determined under
-- §23331. First contact is the earliest of incorporation,
-- registration and commencement. No proration for a short year.
def term (starts : List Nat) (effectiveEnd cessation : Option Nat) :=
  (starts.min?, effectiveEnd.bind fun b => cessation.map fun c => max b c)

def floor2025 (a : Corp.Activities) (d : Bool) (x : Special) :=
  if !(a.incorporatedHere || a.qualifiedHere || d) || Corp.shortYear a ||
    x.otherwiseExempt || x.creditUnion || x.oldDomesticDissolutionBeforeYearNeverResumed ||
    x.coopPost1993FirstCertifiedTaxableYear.any (fun y => y ≤ 2025 && 2025 < y+5) ||
    x.military.any (deployment 2025) || (Corp.firstYear a && !x.excludedFromFirstYearUnderF2) then 0
  else if a.incorporatedHere && minor x.businessWhenFormed then 25 else 800

-- §23153(e) concerns only qualified 1999 new corporations.
-- The top-up is due with the unextended second-year return.
def topUp1999 (incorporatedAndSecondYearIn1999 newEligibleNonSubsidiary : Bool)
    (reasonableEstimate groupReportableGrossNetOfReturns : Nat) :=
  if incorporatedAndSecondYearIn1999 && newEligibleNonSubsidiary && reasonableEstimate ≤ 1000000 then
    some (500,if groupReportableGrossNetOfReturns > 1000000 then 300 else 0)
  else none

inductive MinimumQuestion where
  | annual (a : Corp.Activities) (doesBusiness : Bool) (x : Special)
  | exposure (starts : List Nat) (end23331 cessation : Option Nat)
  | old (timing eligible : Bool) (estimated observed : Nat)
  | increase (old proposed : Nat)

inductive Amount where
  | tax (n : Nat)
  | term (v : Option Nat × Option Nat)
  | old (n : Option (Nat × Nat))
  | lawfulAnnualIncrease (yes : Bool)

def minimumRule : MinimumQuestion → Amount
  | .annual a d x => .tax (floor2025 a d x)
  | .exposure s e c => .term (term s e c)
  | .old t q est got => .old (topUp1999 t q est got)
  | .increase n k => .lawfulAnnualIncrease (10*k ≤ 11*n)

def minimumCharge : Article "CA:23153" := ⟨direct (fun _ => true) minimumRule⟩

def ordinary : Special := ⟨false,false,none,false,.ordinary,none,false⟩

theorem agrees_with_ordinary (a : Corp.Activities) (d : Bool) :
    (floor2025 a d ordinary:Int) = Enterprise.minimum (Corp.status a d) := by
  simp [floor2025,ordinary,minor,Corp.status,Enterprise.minimum]
  grind

structure Nonprofit where
  formEligible : Bool
  operatedExemptionRevoked23777aOr6033j : Bool
  neverActiveSinceFormation : Bool
  noActiveTransactionsThisYearCertified : Bool
  stoppedAll : Bool
  writtenRequest : Date
  asOf : Date
  dissolved : Option Date
  restartedAfterRequest : Bool
  unpaid23153AndAdditions : Nat
  unpaid19141 : Nat
  unpaid23501or23731AndAdditions : Nat

inductive Abatement where
  | barred | conditional | sustained | undone
  deriving DecidableEq

def abate (x : Nonprofit) : Abatement :=
  if !(x.formEligible && (x.operatedExemptionRevoked23777aOr6033j || x.neverActiveSinceFormation) &&
    x.noActiveTransactionsThisYearCertified && x.stoppedAll) then .barred
  else if x.restartedAfterRequest then .undone
  else if x.dissolved.any (fun d => ISO.within x.writtenRequest 12 d && d.stamp ≤ x.asOf.stamp)
    then .sustained
  else if x.asOf.stamp ≤ (ISO.afterMonths x.writtenRequest 12).stamp then .conditional else .undone

def remaining (x : Nonprofit) :=
  (if abate x == .barred || abate x == .undone then x.unpaid23153AndAdditions+x.unpaid19141 else 0)
     + x.unpaid23501or23731AndAdditions

def nonprofit : Article "CA:23156" := ⟨direct (fun x => x.writtenRequest.stamp ≤ x.asOf.stamp)
  (fun x => (abate x,remaining x,"FTB rules without Government Code Ch. 3.5."))⟩

theorem never_abate_income (x : Nonprofit) : x.unpaid23501or23731AndAdditions ≤ remaining x := by
  unfold remaining; omega

theorem restart_restores (x : Nonprofit) (h : x.restartedAfterRequest = true) :
    remaining x = x.unpaid23153AndAdditions+x.unpaid19141+x.unpaid23501or23731AndAdditions := by
  simp [remaining,abate,h]
  grind

end TaxLaw.Franchise
