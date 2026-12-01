import TaxLaw.CheckCaliforniaHistoricalLoss

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck California StateProcedureLaw

/-- One county and one of the named fiscal years. Where §196.4 covers
    two different fires and fiscal years, the accounts remain separate. -/
structure AuditorReport where
  certifyToDirectorCents : Nat
  specifiedFiscalPeriodStarts : Option Date
  prescribedDate : Date
  asSoonAsPossibleThereafter : Bool
  finalCutoff : Option Date
  deriving Repr, ToJson, DecidableEq

def certifyLoss (s : GrantSchedule) (x : CountyGrantLedger) : Outcome AuditorReport :=
  let a := s.program
  let endDate := scheduleDate a.estimateBy
  let start := if endDate.month == 6 then some (⟨endDate.year-1,7,1⟩ : Date) else none
  ordinaryWhen (countyClaim a x)
    ⟨rollLoss s x x.fiscalStart false,start,endDate,a.asapIfAfter,a.absoluteLimit.map scheduleDate⟩

def certifiedLoss (s : GrantSchedule) (x : CountyGrantLedger) : Outcome AuditorReport → Prop :=
  effectLaw (disasterCounty s.program x) fun r =>
    r.prescribedDate = scheduleDate s.program.estimateBy ∧
    (r.prescribedDate.month = 6 → r.specifiedFiscalPeriodStarts = some ⟨r.prescribedDate.year-1,7,1⟩) ∧
    (r.prescribedDate.month ≠ 6 → r.specifiedFiscalPeriodStarts = none) ∧
    r.asSoonAsPossibleThereafter = s.program.asapIfAfter ∧
    (∀ d, r.finalCutoff = some d ↔ ∃ n, s.program.absoluteLimit = some n ∧ scheduleDate n = d) ∧
    countyRevenue s x x.fiscalStart false r.certifyToDirectorCents

theorem certifyLoss_agrees (s : GrantSchedule) (x : CountyGrantLedger) (y : Outcome AuditorReport) :
    certifyLoss s x = y ↔ certifiedLoss s x y := by
  apply effect_agrees (countyClaim_agrees s.program x)
  rintro ⟨a,xStart,b,c,d⟩
  simp only [AuditorReport.mk.injEq,←rollLoss_agrees]
  rw [option_iff_some _ d]
  simp
  grind

structure GrantAllocation where
  ledger : CountyGrantLedger
  certifiedUnder : String
  countyCertifiedToDirectorOn : Date
  directorVerifiedOn : Option Date
  amountVerifiedCents : Nat
  controllerReceivedCertification : Option Date
  nonworkingHolidays : List Date
  deriving Repr, ToJson, FromJson

structure FundTransfer where
  directorCertifyBy : Option Date
  controllerAllocateBy : Option Date
  verifiedCentsToAllocate : Option Nat
  deriving Repr, ToJson, DecidableEq

def controllerDue (x : GrantAllocation) : Option Date :=
  x.controllerReceivedCertification.bind fun d => TraderRights.businessAfter d 10 x.nonworkingHolidays

def financeDates (x : GrantAllocation) : Bool :=
  let certification := x.countyCertifiedToDirectorOn
  certification.valid && x.directorVerifiedOn.all (fun v => v.valid && certification.stamp ≤ v.stamp) &&
    x.controllerReceivedCertification.all (fun c => c.valid && (controllerDue x).isSome &&
      x.directorVerifiedOn.any (·.stamp ≤ c.stamp))

def allocationChronology (x : GrantAllocation) : Prop :=
  x.countyCertifiedToDirectorOn.valid ∧
  (∀ v, x.directorVerifiedOn = some v → v.valid ∧ v.stamp ≥ x.countyCertifiedToDirectorOn.stamp) ∧
  ∀ c, x.controllerReceivedCertification = some c →
    c.valid ∧ TraderRights.businessAfter c 10 x.nonworkingHolidays ≠ none ∧
      ∃ v, x.directorVerifiedOn = some v ∧ v.stamp ≤ c.stamp

theorem financeDates_agree (x : GrantAllocation) : financeDates x = true ↔ allocationChronology x := by
  unfold financeDates allocationChronology controllerDue
  have available (o : Option Date) : o.isSome = true ↔ o ≠ none := by cases o <;> simp
  cases x.controllerReceivedCertification <;> cases x.directorVerifiedOn <;> simp [available] <;> grind

def transferDates (x : GrantAllocation) (countyDeadline : Bool) : FundTransfer :=
  let trigger := if countyDeadline then some x.countyCertifiedToDirectorOn else x.directorVerifiedOn
  ⟨trigger.map (Statute.plusDays 30),controllerDue x,
    x.directorVerifiedOn.map (fun _ => x.amountVerifiedCents)⟩

def transferObligations (x : GrantAllocation) (countyDeadline : Bool) (r : FundTransfer) : Prop :=
  (∀ d, r.controllerAllocateBy = some d ↔ ∃ received, x.controllerReceivedCertification = some received ∧
      TraderRights.businessAfter received 10 x.nonworkingHolidays = some d) ∧
  (∀ d, r.directorCertifyBy = some d ↔
      (countyDeadline ∧ Statute.plusDays 30 x.countyCertifiedToDirectorOn = d) ∨
      (¬countyDeadline ∧ ∃ v, x.directorVerifiedOn = some v ∧ Statute.plusDays 30 v = d)) ∧
  (∀ n, r.verifiedCentsToAllocate = some n ↔ x.directorVerifiedOn ≠ none ∧ n = x.amountVerifiedCents)

theorem transferDates_agree (x : GrantAllocation) (c : Bool) (r : FundTransfer) :
    transferDates x c = r ↔ transferObligations x c r := by
  obtain ⟨d,b,n⟩ := r
  simp only [transferObligations,transferDates,controllerDue,FundTransfer.mk.injEq]
  rw [option_iff_some _ d,option_iff_some _ b,option_iff_some _ n]
  cases c <;> cases x.directorVerifiedOn <;> cases x.controllerReceivedCertification <;>
    simp <;> grind

def allocationData := "Dates of the county certificate, verification, state receipt and working-day calendar"

def allocateCounty (a : Weather.Aid) (fromCounty : Bool) (x : GrantAllocation) : Outcome FundTransfer :=
  recordWhen (countyClaim a x.ledger && x.certifiedUnder == a.estimateSection)
    (financeDates x) allocationData (transferDates x fromCounty)

def allocatedCounty (a : Weather.Aid) (fromCounty : Bool) (x : GrantAllocation) : Outcome FundTransfer → Prop :=
  recordLaw (a.estimateSection = x.certifiedUnder ∧ disasterCounty a x.ledger)
    (allocationChronology x) allocationData (transferObligations x fromCounty)

theorem allocateCounty_agrees (a : Weather.Aid) (c : Bool) (x : GrantAllocation) (y : Outcome FundTransfer) :
    allocateCounty a c x = y ↔ allocatedCounty a c x y := by
  apply record_agrees _ (financeDates_agree x) (transferDates_agree x c)
  simp only [Bool.and_eq_true, beq_iff_eq, countyClaim_agrees]; grind

structure GrantClosing where
  ledger : CountyGrantLedger
  /-- The allocation attributable to this county, fiscal year and act. -/
  initiallyAllocatedCents : Nat
  alreadyReturnedToGeneralFund : Nat
  alreadySupplementedToCounty : Nat
  deriving Repr, ToJson, FromJson

structure GrantBalance where
  statutoryReconciliationBy : Date
  asSoonAsPossibleThereafter : Bool
  lossCents : Nat
  lossForSupplementCents : Nat
  originalRemitToControllerForGeneralFund : Nat
  originalSupplementToCounty : Nat
  unreconciledToGeneralFund : Nat
  unreconciledToCounty : Nat
  deriving Repr, ToJson, DecidableEq

def settleCounty (s : GrantSchedule) (x : GrantClosing) : Outcome GrantBalance :=
  let l := x.ledger
  let grant := s.program
  let loss := rollLoss s l l.fiscalStart true
  let supplement := s.excessYear.map (fun year => rollLoss s l year true) |>.getD loss
  let owes := x.initiallyAllocatedCents - loss
  let receives := supplement - x.initiallyAllocatedCents
  ordinaryWhen (countyClaim grant l)
    ⟨scheduleDate grant.reconcileBy,grant.asapIfRemitAfter,loss,supplement,owes,receives,
     owes - x.alreadyReturnedToGeneralFund,receives - x.alreadySupplementedToCounty⟩

def settledCounty (s : GrantSchedule) (x : GrantClosing) : Outcome GrantBalance → Prop :=
  let grant := s.program
  let paid := x.initiallyAllocatedCents
  effectLaw (disasterCounty grant x.ledger) fun r =>
    countyRevenue s x.ledger x.ledger.fiscalStart true r.lossCents ∧
    countyRevenue s x.ledger (s.excessYear.getD x.ledger.fiscalStart) true r.lossForSupplementCents ∧
    r.statutoryReconciliationBy = scheduleDate grant.reconcileBy ∧
    r.asSoonAsPossibleThereafter = grant.asapIfRemitAfter ∧
    r.originalRemitToControllerForGeneralFund + min r.lossCents paid = paid ∧
    r.originalSupplementToCounty + min paid r.lossForSupplementCents = r.lossForSupplementCents ∧
    r.unreconciledToCounty + min r.originalSupplementToCounty x.alreadySupplementedToCounty =
      r.originalSupplementToCounty ∧
    r.unreconciledToGeneralFund + min r.originalRemitToControllerForGeneralFund x.alreadyReturnedToGeneralFund =
      r.originalRemitToControllerForGeneralFund

theorem settleCounty_agrees (s : GrantSchedule) (x : GrantClosing) (y : Outcome GrantBalance) :
    settleCounty s x = y ↔ settledCounty s x y := by
  apply effect_agrees (countyClaim_agrees s.program x.ledger)
  rintro ⟨a,b,c,d,e,f,g,h⟩
  simp only [GrantBalance.mk.injEq,←rollLoss_agrees]
  cases s.excessYear <;> simp <;> grind

def grantExample (a : Weather.Aid) : CountyGrantLedger :=
  let sample := disasterGrantExample a
  let w := a.eligible.head?
  let tag := (w.map (·.event)).getD ""
  let event := match tag with
    | "riot" => RelatedEvent.riot
    | "fire-related" | "fire" => .fire
    | "Fountain" => .fountainFire
    | "quake-related" => .quakeOrAftershockCasualty
    | "storm-related" => .stormCasualty
    | "freeze-related-winter" => .freezeCasualty
    | _ => .none
  let groups := sample.groups.map fun g =>
    let episode := if tag == "flood" then {g.episode with flooding := true}
      else if tag == "quake" then {g.episode with hazard := .quake} else g.episode
    let winter := tag == "freeze-related-winter"
    let day : Date := ⟨1998,12,24⟩
    let record := if winter then
      {g with
        episode := { episode with disaster := declaredExample sample.county day, proclamationDate := day },
        losses := g.losses.map fun r => {r with property := damagedHome sample.county day} }
      else {g with episode}
    (⟨record,"",event,winter⟩ : DisasterRollGroup)
  ⟨sample.county,(w.map (·.fiscalStart)).getD 0,groups⟩

def countyCertification (a : Weather.Aid) (a1 : Bool) : Rule :=
  let s : GrantSchedule := ⟨a,a1,none⟩
  rule (certifiedLoss s) (certifyLoss s) (certifyLoss_agrees s) (grantExample a)

def countyAllocation (a : Weather.Aid) (c : Bool) : Rule :=
  let due := scheduleDate a.estimateBy
  let d := if due.year < 1994 then Statute.plusDays 90 due else due
  rule (allocatedCounty a c) (allocateCounty a c) (allocateCounty_agrees a c)
    ⟨grantExample a,a.estimateSection,d,some d,6500,some (Statute.plusDays 2 d),[]⟩

def countyReconciliation (a : Weather.Aid) (a1 : Bool) (excessYear : Option Nat) : Rule :=
  let s : GrantSchedule := ⟨a,a1,excessYear⟩
  rule (settledCounty s) (settleCounty s) (settleCounty_agrees s) ⟨grantExample a,6500,0,0⟩

theorem earlier_roll_failure_and_repayment :
    let a := Weather.terms195_176
    let ledger := grantExample a
    let s : GrantSchedule := ⟨a,true,none⟩
    settleCounty s ⟨ledger,6500,0,300⟩ = .ordinary ⟨⟨2012,6,30⟩,false,6900,6900,0,400,0,100⟩ ∧
    settleCounty s ⟨ledger,7100,100,0⟩ = .ordinary ⟨⟨2012,6,30⟩,false,6900,6900,200,0,100,0⟩ ∧
    certifyLoss s {ledger with fiscalStart := 2025} = .outside := by decide +kernel

open Weather in
def historicalPrograms : List Weather.Aid :=
  [terms195_101,terms195_104,terms195_107,terms195_110,terms195_116,terms195_120,terms195_123,
   terms195_128,terms195_131,terms195_134,terms195_137,terms195_140,terms195_143,terms195_164,
   terms195_167,terms195_170,terms195_176,terms195_2,terms195_5,terms195_71,terms195_77,
   terms195_80,terms195_83,terms195_86,terms195_89,terms195_92,terms195_95,terms195_98,terms196_1,
   terms196_4,terms196_61,terms196_65,terms196_7,terms196_9133,terms196_9143,terms196_9153,
   terms196_94,terms196_97]

theorem historic_certificates_only (grant : Weather.Aid) (h : grant ∈ historicalPrograms)
    (x : CountyGrantLedger) (recent : 2024 ≤ x.fiscalStart) : ¬disasterCounty grant x := by
  have history : historicalPrograms.all (fun a => a.eligible.all (fun w => w.fiscalStart < 2024)) := by
    decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at history
  exact noCurrentFiscalAwards grant x recent (history grant h)

end TaxLaw.CheckCalifornia
