import TaxLaw.BaseYear

/-! RTC §170. Independent stages: eligibility and initiation,
    proportional relief, appeal/entry, repair. Simulated regular
    annual bill uses cents and assumes no further change that FY. -/
namespace TaxLaw.Calamity
open SourceReading Lean California

inductive Fire where
  | palisades | eaton | hurst | lidia | sunset | woodley | mountain | franklin | other
  deriving Repr, DecidableEq, ToJson, FromJson

def yearOf : Fire → Option Nat
  | .mountain | .franklin => some 2024
  | .other => none
  | _ => some 2025

inductive Cause where
  | majorDeclaredSameCauseIncludingRestrictedAccess
  | misfortuneOrCalamity
  | publicLandPossessoryEntryRestrictedIncludingDrought
  | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Ordinance where
  currentOrPreservedBy170k : Bool
  inEffectivePeriodOrNotRepealed : Bool
  majorDeclared : Bool
  misfortune : Bool
  publicLand : Bool
  assessorGeneralAuthorityIncludingDate : Bool
  laterLimit : Option Date
  deriving Repr, ToJson, FromJson

structure Damage where
  ordinance : Ordinance
  day : Date
  reviewedOn : Date
  taxableLocalPropertyNoClaimantFault : Bool
  cause : Cause
  fire : Fire
  governorEmergencyForThatFire : Bool
  deriving Repr, ToJson, FromJson

def eligible (d : Damage) :=
  let o := d.ordinance
  d.taxableLocalPropertyNoClaimantFault && o.currentOrPreservedBy170k && o.inEffectivePeriodOrNotRepealed &&
    match d.cause with
    | .majorDeclaredSameCauseIncludingRestrictedAccess => o.majorDeclared
    | .misfortuneOrCalamity => o.misfortune
    | .publicLandPossessoryEntryRestrictedIncludingDrought => o.misfortune && o.publicLand
    | .other => false

def extended (d : Damage) :=
  d.reviewedOn.stamp ≥ 20251010 && d.governorEmergencyForThatFire && yearOf d.fire == some d.day.year

def untilDate (d : Damage) (months : Nat) : Date :=
  let base := ISO.afterMonths d.day months
  let o := d.ordinance.laterLimit.getD base
  if base.stamp < o.stamp then o else base

def deadline (d : Damage) := untilDate d (if extended d then 24 else 12)

theorem no_shortening (d : Damage) (a : Date) (h : d.ordinance.laterLimit = some a) :
    a.stamp ≤ (deadline d).stamp := by unfold deadline untilDate; simp only [h,Option.getD_some]; grind

theorem covered_fires (d : Damage) :
    extended d = true ↔ 20251010 ≤ d.reviewedOn.stamp ∧ d.governorEmergencyForThatFire = true ∧
      yearOf d.fire = some d.day.year := by simp [extended,and_assoc]

structure Application where
  received : Date
  assesseeOrLiablePerson : Bool
  writtenConditionValueAndDamageAmount : Bool
  perjuryDeclaration : Bool
  signedOutsideAndAffidavit : Bool
  ownerRespondingUnderD1 : Bool
  deriving Repr, ToJson, FromJson

def regular (d : Damage) (a : Application) :=
  a.assesseeOrLiablePerson && a.writtenConditionValueAndDamageAmount &&
    (a.perjuryDeclaration || a.signedOutsideAndAffidavit) &&
    d.day.stamp ≤ a.received.stamp && a.received.stamp ≤ (deadline d).stamp

structure Claim where
  damage : Damage
  application : Option Application
  assessorFindsPotentialReliefOn : Option Date
  boardApprovedParticularProperty : Bool
  assessorInitiated : Bool
  deriving Repr, ToJson, FromJson

inductive Processing where
  | notEligible | noApplicationYet | lateOrIncomplete | appraise | initiateAndNotifyOwner
  | sendLastOwnerForm (statutoryD1 : Date) (mayInitiate : Bool)
  | review
  deriving Repr, DecidableEq, ToJson

def assessorMay (x : Claim) :=
  x.damage.ordinance.assessorGeneralAuthorityIncludingDate || x.boardApprovedParticularProperty

def officer (x : Claim) : Processing :=
  let first := x.damage.day
  if x.assessorFindsPotentialReliefOn.any (ISO.within first 12) then
    if x.assessorInitiated then if assessorMay x then .initiateAndNotifyOwner else .review
    else .sendLastOwnerForm (ISO.afterMonths first 12) (assessorMay x)
  else if x.assessorInitiated then .review else .noApplicationYet

def process (x : Claim) : Processing :=
  let d := x.damage
  if !eligible d then .notEligible
  else match x.application with
  | none => officer x
  | some a =>
    if !regular d a then .lateOrIncomplete
    -- (m) expressly overrides (a), but does not name the separate
    -- 12-month response provision in (d)(1). Escalate any conflict.
    else if a.ownerRespondingUnderD1 && !ISO.within d.day 12 a.received then .review
    else .appraise

theorem may_not_self_initiate (x : Claim) (no : assessorMay x = false) :
    officer x ≠ .initiateAndNotifyOwner := by unfold officer; grind

structure Component where
  fullBefore : Nat
  fullAfter : Nat
  enrolledBefore : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

def loss (c : Component) := c.fullBefore - c.fullAfter

-- Actual cash loss caps the prorated reduction. Component values
-- are dollars. Use nearest cent to keep the demonstration reproducible.
def reduction (c : Component) :=
  min (100*c.enrolledBefore) <| min (100*loss c)
    ((100*c.enrolledBefore * loss c + c.fullBefore/2)/c.fullBefore)

structure Inventory where
  land : Component
  improvements : Component
  personal : Component
  deriving Repr, DecidableEq, ToJson, FromJson

def actual (i : Inventory) :=
  (i.land.fullBefore+i.improvements.fullBefore+i.personal.fullBefore) -
    (i.land.fullAfter+i.improvements.fullAfter+i.personal.fullAfter)
def enrolled (i : Inventory) :=
  100*(i.land.enrolledBefore+i.improvements.enrolledBefore+i.personal.enrolledBefore)
def reduces (i : Inventory) :=
  if actual i < 10000 then 0
  else min (100*actual i) (reduction i.land + reduction i.improvements + reduction i.personal)

theorem hard_limits (i : Inventory) :
    reduces i ≤ enrolled i ∧ reduces i ≤ 100*actual i ∧ (actual i < 10000 → reduces i = 0) := by
  unfold reduces enrolled reduction
  split <;> omega

-- Number of WHOLE fiscal months before the month of damage.
def priorMonths (month : Nat) := if month < 7 then month + 5 else month - 7

theorem includes_damage_month (d : Date) (v : d.valid = true) :
    priorMonths d.month < 12 ∧ 1 ≤ 12-priorMonths d.month := by
  simp only [Date.valid,Bool.and_eq_true,decide_eq_true_eq] at v
  unfold priorMonths; split <;> omega

-- First and second liabilities refer to the whole relevant span.
-- For supplemental taxes use only the covered §75.41(b) months.
def prorate (old changed months before : Nat) :=
  (old*before + changed*(months-before) + months/2)/months

structure Adjustment where
  spanMonths : Nat
  monthsBeforeDamage : Nat
  preEventTaxForSpan : Nat
  damagedTaxForSpan : Nat
  alreadyPaid : Nat

def adjustedBill (s : Adjustment) :=
  let a := prorate s.preEventTaxForSpan s.damagedTaxForSpan s.spanMonths s.monthsBeforeDamage
  (a,s.alreadyPaid - a,a - s.alreadyPaid)

theorem one_refund (s : Adjustment) :
    let (tax,refund,outstanding) := adjustedBill s
    tax + refund = s.alreadyPaid + outstanding ∧ (refund = 0 ∨ outstanding = 0) := by
  unfold adjustedBill; simp only; omega

def useNextFY (d : Date) := 101 < d.month*100+d.day && d.month < 7

-- If fully restored the next FY, prorate again using the supplied
-- number of months of damage/restoration. No date is inferred here.
def nextFY (d : Date) (damagedTax restoredTax : Nat) (monthsDamaged : Option Nat) :=
  if useNextFY d then
    some (monthsDamaged.map (prorate damagedTax restoredTax 12) |>.getD damagedTax)
  else none

structure Appeal where
  mailed : Date
  requested : Option Date
  appealsBoardEstablished1620 : Bool
  decided : Bool
  reductionEntered : Bool
  supplementalProcedureConsistent : Bool

structure Procedure where
  assessorWrittenNoticeAndAppealThrough : Date
  appealsBoardInsteadOfSupervisors : Bool
  hearAsOutOfPeriod : Bool
  damagedDecisionFinal : Bool
  presumesSubsequentValue : Bool
  clerkRatherThanAssessorForwardsToAuditorToEnroll : Bool
  judicialReviewOnly : Bool
  mayUseSupplementalProcedure : Bool
  excessRefundUnder5096OrBoardOrderWithoutClaim : Bool

def procedure (x : Appeal) : Procedure :=
  let h := x.requested.any (ISO.within x.mailed 6)
  ⟨ISO.afterMonths x.mailed 6,x.appealsBoardEstablished1620,h,h && x.decided,false,
    h && x.decided,x.reductionEntered,x.supplementalProcedureConsistent,true⟩

structure Repair where
  damagedAssessment : Nat
  annualIndices : List BaseYear.Annual
  previousFactored : Nat
  completionPPM : Nat

def partialValue (r : Repair) : Option Nat := do
  let indexed ← BaseYear.compound r.damagedAssessment r.annualIndices
  return indexed + ppm (r.previousFactored - r.damagedAssessment) r.completionPPM

structure Restored where
  completion : Date
  fullCash : Nat
  factoredAsAdjusted70c : Nat
  currentRoll : Nat
  rollBeingPrepared : Nat

structure Addition where
  newTaxable : Nat
  currentDelta : Int
  preparedDelta : Option Int
  enrollRevisedAtNextLien : Bool
  deriving DecidableEq

def complete (r : Restored) : Addition :=
  let a := min r.fullCash r.factoredAsAdjusted70c
  ⟨a,(a:Int)-r.currentRoll,
    if r.completion.month ≤ 5 then some ((a:Int)-r.rollBeingPrepared) else none,true⟩

theorem two_rolls (r : Restored) :
    ((complete r).preparedDelta.isSome ↔ r.completion.month ≤ 5) ∧
      (complete r).newTaxable ≤ r.factoredAsAdjusted70c := by unfold complete; grind

-- Separate legal acts need not occur together or on the same date.
-- The surrounding Subject must establish the prerequisites of its stage.
inductive Stage where
  | intake (x : Claim) | relief (i : Inventory) | bill (s : Adjustment)
  | nextYear (date : Date) (damagedTax restoredTax : Nat) (months : Option Nat)
  | hearing (a : Appeal) | partialRepairUntilReset (r : Repair) | fullRepair (r : Restored)

inductive Result where
  | intake (lastDay : Date) (step : Processing)
  | monetary (amount : Option Nat)
  | adjusted (amount : Nat × Nat × Nat)
  | rights (p : Procedure)
  | full (a : Addition)

def decision : Stage → Result
  | .intake x => .intake (deadline x.damage) (process x)
  | .relief i => .monetary (some (reduces i))
  | .bill s => .adjusted (adjustedBill s)
  | .nextYear d a b t => .monetary (nextFY d a b t)
  | .hearing a => .rights (procedure a)
  | .partialRepairUntilReset r => .monetary (partialValue r)
  | .fullRepair r => .full (complete r)

def disaster : Article "CA:170" := ⟨direct (fun _ => true) decision⟩

structure Filing where
  claim : Claim
  components : Inventory
  adValoremPPM : Nat
  paidCents : Nat
  verifiedIndependentAppraisalsAndFullYearRegularRollOnly : Bool
  deriving Repr, ToJson, FromJson

structure Relief where
  taxableBeforeCents : Nat
  taxableAfterCents : Nat
  monthsDamaged : Nat
  liabilityCents : Nat
  refundCents : Nat
  outstandingCents : Nat
  computeNextFiscalYearUsingReassessment : Bool
  deriving DecidableEq, Repr, ToJson

structure Response where
  extendedWindow : Bool
  applicationDeadline : Date
  status : Processing
  fullCashDeclineDollars : Nat
  thresholdMet : Bool
  revised : Option Relief
  deriving DecidableEq, Repr, ToJson

def revise (f : Filing) : Relief :=
  let d := f.claim.damage.day
  let before := enrolled f.components
  let after := before - reduces f.components
  let m := priorMonths d.month
  let (due,refund,openBalance) := adjustedBill
    ⟨12,m,ppm before f.adValoremPPM,ppm after f.adValoremPPM,f.paidCents⟩
  ⟨before,after,12-m,due,refund,openBalance,useNextFY d⟩

def decideRelief (f : Filing) : Response :=
  let d := f.claim.damage
  let status := process f.claim
  let decline := actual f.components
  let pass := decline ≥ 10000
  let q := if (status == .appraise || status == .initiateAndNotifyOwner) && pass
           then some (revise f) else none
  ⟨extended d,deadline d,status,decline,pass,q⟩

theorem no_silent_relief (f : Filing) :
    (decideRelief f).revised.isSome ↔ eligible f.claim.damage ∧ 10000 ≤ actual f.components ∧
      (process f.claim = .appraise ∨ process f.claim = .initiateAndNotifyOwner) := by
  unfold decideRelief
  have h : eligible f.claim.damage = false → process f.claim = .notEligible := by
    intro k; simp [process,k]
  grind

def calculate (f : Filing) : Except String Response := do
  let x := f.claim
  let d := x.damage
  let v := f.components
  let dates := [d.day,d.reviewedOn,deadline d,ISO.afterMonths d.day 12,ISO.afterMonths d.day 24] ++
    d.ordinance.laterLimit.toList ++ x.assessorFindsPotentialReliefOn.toList ++
    (x.application.map (·.received)).toList
  if !f.verifiedIndependentAppraisalsAndFullYearRegularRollOnly || !dates.all Date.valid ||
     (d.day.year != 2025 && !(d.day.year == 2024 && yearOf d.fire == some 2024)) ||
     d.day.stamp > d.reviewedOn.stamp ||
     x.application.any (fun a => a.received.stamp > d.reviewedOn.stamp) ||
     x.assessorFindsPotentialReliefOn.any (fun a => a.stamp > d.reviewedOn.stamp) ||
     f.adValoremPPM == 0 || f.adValoremPPM > 1000000 ||
     [v.land,v.improvements,v.personal].any
       (fun c => c.fullAfter > c.fullBefore || c.enrolledBefore > c.fullBefore) then
    throw "Review casualty, competing changes, legal filing dates, appraisals or rate"
  return decideRelief f

def exampleClaim (cause : Fire) : Filing :=
  let o : Ordinance := ⟨true,true,true,true,false,false,none⟩
  let d := Damage.mk o ⟨2025,1,7⟩ ⟨2026,1,8⟩ true
    .majorDeclaredSameCauseIncludingRestrictedAccess cause true
  let a : Application := ⟨⟨2026,1,8⟩,true,true,true,false,false⟩
  ⟨⟨d,some a,none,false,false⟩,⟨⟨400000,400000,200000⟩,⟨600000,150000,400000⟩,⟨0,0,0⟩⟩,11000,660000,true⟩

theorem extension_matters :
    ((calculate (exampleClaim .palisades)).toOption.map
        fun a => (a.applicationDeadline.stamp,a.revised.map (·.refundCents))) = some (20270107,some 165000) ∧
    ((calculate (exampleClaim .other)).toOption.map
        fun a => (a.applicationDeadline.stamp,a.status,a.revised.isSome)) = some (20260107,.lateOrIncomplete,false) :=
  by decide +kernel

end TaxLaw.Calamity
