import TaxLaw.CheckCaliforniaHazardousNotice
import TaxLaw.Home

namespace TaxLaw.CheckCalifornia.Amendment
open Lean StatutoryCheck California


structure TelephonePlan where
  determination : Date
  calculationSummaryReleased : Date
  supplierNameAndLinesRequested : Option Date
  approved911CostIncludingNextGenerationAndIncrementalCents : Nat
  approved988CostIncludingIncrementalCents : Nat
  balance911Cents : Nat
  balance988Cents : Nat
  forecastChargeableLineMonths : Nat
  chargeablePostpaidLineMonths : Nat
  chargeablePrepaidCaliforniaSales : Nat
  deriving Repr, ToJson, FromJson

structure SurchargeAmounts where
  proposed911NumeratorCents : Nat
  proposed988NumeratorCents : Nat
  denominator : Nat
  collectPublished911ForCY2025Cents : Option Nat
  collectPublished988ForCY2025Cents : Option Nat
  deriving Repr, ToJson, DecidableEq

def statutoryCaps (x : TelephonePlan) : SurchargeAmounts :=
  let n := x.forecastChargeableLineMonths
  let items := x.chargeablePostpaidLineMonths+x.chargeablePrepaidCaliforniaSales
  ⟨min (x.approved911CostIncludingNextGenerationAndIncrementalCents-x.balance911Cents) (80*n),
   min (x.approved988CostIncludingIncrementalCents-x.balance988Cents) (30*n),n,
   if x.determination.year == 2024 then some (41*items) else none,
   if x.determination.year == 2024 then some (8*items) else none⟩

def feeQuotients (x : TelephonePlan) (s : SurchargeAmounts) : Prop :=
  let billed := x.chargeablePrepaidCaliforniaSales+x.chargeablePostpaidLineMonths
  s.denominator = x.forecastChargeableLineMonths ∧
  s.proposed911NumeratorCents =
    min (s.denominator*80) (x.approved911CostIncludingNextGenerationAndIncrementalCents-x.balance911Cents) ∧
  s.proposed988NumeratorCents =
    min (s.denominator*30) (x.approved988CostIncludingIncrementalCents-x.balance988Cents) ∧
  ((x.determination.year+1 = 2025 ∧
     s.collectPublished911ForCY2025Cents = some (billed*41) ∧ s.collectPublished988ForCY2025Cents = some (billed*8)) ∨
   (x.determination.year+1 ≠ 2025 ∧
     s.collectPublished911ForCY2025Cents = none ∧ s.collectPublished988ForCY2025Cents = none))

theorem caps_agree (x : TelephonePlan) (a : SurchargeAmounts) :
    statutoryCaps x = a ↔ feeQuotients x a := by
  rcases a with ⟨p,q,n,s,t⟩
  simp [statutoryCaps,feeQuotients]
  grind

structure TelephoneDates where
  priorYearSupplierCategoryReportingBy : Date
  respondToCDTFABy : Option Date
  summaryAtLeastThirtyDaysAhead : Bool
  bothRatesToCDTFABy : Date
  determinedInTime : Bool
  ratesEffective : Date
  consultCalHHSAndDHCSOn988 : Bool
  writeBothRegarding988ByOrSoonAsPossibleAfter : Option Date
  deriving Repr, ToJson, DecidableEq

def decisionSchedule (x : TelephonePlan) : TelephoneDates :=
  let d := x.determination
  let added := decide (20260918 ≤ d.stamp)
  ⟨⟨d.year,8,1⟩, x.supplierNameAndLinesRequested.map (Statute.plusDays 45),
    Home.ordinal x.calculationSummaryReleased + 30 ≤ Home.ordinal d,⟨d.year,10,1⟩,
    d.stamp ≤ (Date.mk d.year 10 1).stamp,⟨d.year+1,1,1⟩,added,
    if added then some ⟨d.year,9,1⟩ else none⟩

def timetable (x : TelephonePlan) (a : TelephoneDates) : Prop :=
  let y := x.determination.year
  a.priorYearSupplierCategoryReportingBy = ⟨y,8,1⟩ ∧
  a.respondToCDTFABy = x.supplierNameAndLinesRequested.map (Statute.plusDays 45) ∧
  (a.summaryAtLeastThirtyDaysAhead ↔ Home.ordinal x.determination ≥ Home.ordinal x.calculationSummaryReleased+30) ∧
  a.bothRatesToCDTFABy = ⟨y,10,1⟩ ∧
  (a.determinedInTime ↔ x.determination.stamp ≤ a.bothRatesToCDTFABy.stamp) ∧
  a.ratesEffective = ⟨y+1,1,1⟩ ∧
  (a.consultCalHHSAndDHCSOn988 ↔ 20260918 ≤ x.determination.stamp) ∧
  a.writeBothRegarding988ByOrSoonAsPossibleAfter =
    if a.consultCalHHSAndDHCSOn988 then some ⟨y,9,1⟩ else none

theorem schedule_agrees (x : TelephonePlan) (a : TelephoneDates) :
    decisionSchedule x = a ↔ timetable x a := by
  rcases a with ⟨b,r,t,n,i,f,c,w⟩
  simp only [decisionSchedule,timetable,TelephoneDates.mk.injEq]
  rw [bool_equivalence _ t,bool_equivalence _ i,bool_equivalence _ c]
  simp
  grind

def supportsEstimates (x : TelephonePlan) : Bool :=
  x.determination.valid && x.calculationSummaryReleased.valid && x.supplierNameAndLinesRequested.all Date.valid &&
  x.forecastChargeableLineMonths > 0 && x.balance911Cents ≤ x.approved911CostIncludingNextGenerationAndIncrementalCents &&
    x.balance988Cents ≤ x.approved988CostIncludingIncrementalCents

def linesReview := "Check determination and publication dates, line counts and fund balance relative to estimated costs."

def telephoneRun (x : TelephonePlan) : Outcome (SurchargeAmounts × TelephoneDates) :=
  recordWhen (x.determination.year ≥ 2024) (supportsEstimates x) linesReview (statutoryCaps x,decisionSchedule x)

def telephoneLaw (x : TelephonePlan) : Outcome (SurchargeAmounts × TelephoneDates) → Prop :=
  recordLaw (2025 ≤ x.determination.year+1) (supportsEstimates x) linesReview
    fun a => feeQuotients x a.1 ∧ timetable x a.2

theorem telephone_agrees (x : TelephonePlan) (y : Outcome (SurchargeAmounts × TelephoneDates)) :
    telephoneRun x = y ↔ telephoneLaw x y := by
  apply record_agrees
  · simp
  · rfl
  · rintro ⟨r,t⟩
    simp [caps_agree,schedule_agrees]

def emergencyLines : TelephonePlan :=
  ⟨⟨2024,10,1⟩,⟨2024,9,1⟩,some ⟨2025,7,1⟩,4100000,800000,0,0,100000,12,3⟩

def emergencyRates : Rule := rule telephoneLaw telephoneRun telephone_agrees emergencyLines

theorem line_months_and_retail_transactions :
    statutoryCaps emergencyLines = ⟨4100000,800000,100000,some 615,some 120⟩ ∧
    (statutoryCaps {emergencyLines with forecastChargeableLineMonths := 1}).proposed988NumeratorCents = 30 ∧
    (decisionSchedule emergencyLines).ratesEffective = ⟨2025,1,1⟩ ∧
    (decisionSchedule emergencyLines).consultCalHHSAndDHCSOn988 = false ∧
    (decisionSchedule {emergencyLines with determination := ⟨2026,9,18⟩}).consultCalHHSAndDHCSOn988 =
      true := by decide +kernel

inductive Expense911 where
  | authorizedRefund | cdtfaAdministration | oesSystemAdministration
  | supplierBillToOESForLocalService | localIncrement | priorActLocalInstallationOrOperation | other
  deriving Repr, ToJson, FromJson, DecidableEq

inductive EmergencyService where
  | basic | centralOfficeIdentification | automaticRouting | incremental | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure EmergencyAccounts where
  action : Date
  paid911Cents : Nat
  paid988Cents : Nat
  refund988Cents : Nat
  cdtfa988Cents : Nat
  stateLifelineAdministration988Cents : Nat
  use911 : Expense911
  legislativeAppropriation911 : Bool
  service : EmergencyService
  incrementalCostApproved : Bool
  oesConcurred : Bool
  previouslyCompensatedByOtherGovernment : Bool
  deriving Repr, ToJson, FromJson

def communicationsAllowed (x : EmergencyAccounts) : Bool :=
  x.service != .other && (x.service != .incremental || x.incrementalCostApproved)

def mayPay911 (x : EmergencyAccounts) : Bool :=
  x.legislativeAppropriation911 &&
    match x.use911 with
    | .other => false
    | .supplierBillToOESForLocalService => communicationsAllowed x
    | .localIncrement => x.incrementalCostApproved && !x.previouslyCompensatedByOtherGovernment
    | .priorActLocalInstallationOrOperation =>
      communicationsAllowed x && !x.previouslyCompensatedByOtherGovernment &&
        (x.service != .incremental || x.oesConcurred)
    | _ => true

def authorized911 (x : EmergencyAccounts) : Prop :=
  let system := x.service = .basic ∨ x.service = .centralOfficeIdentification ∨ x.service = .automaticRouting
  let incremental := x.service = .incremental ∧ x.incrementalCostApproved
  x.legislativeAppropriation911 ∧
    (x.use911 = .oesSystemAdministration ∨ x.use911 = .authorizedRefund ∨ x.use911 = .cdtfaAdministration ∨
    (x.use911 = .supplierBillToOESForLocalService ∧ (system ∨ incremental)) ∨
    (¬x.previouslyCompensatedByOtherGovernment ∧
      ((x.use911 = .localIncrement ∧ x.incrementalCostApproved) ∨
       (x.use911 = .priorActLocalInstallationOrOperation ∧ (system ∨ (incremental ∧ x.oesConcurred))))))

theorem expenditure_agrees (x : EmergencyAccounts) : mayPay911 x ↔ authorized911 x := by
  unfold mayPay911 authorized911 communicationsAllowed
  cases x.use911 <;> cases x.service <;> simp <;> grind

structure AccountFlow where
  cdtfaTransfersToEmergencyTelephoneNumberAccountCents : Nat
  cdtfaTransfersTo988CrisisServicesFundCents : Nat
  consultOnRegulationsAndReportAnnuallyOn988ToDHCSAlongWithOES : Bool
  permitted911Purpose : Bool
  remainderUnderGov53123_4Cents : Nat
  disburse988RemainderToDHCSAlongWithOES : Bool
  deriving Repr, ToJson, DecidableEq

def prior988 (x : EmergencyAccounts) :=
  x.refund988Cents+x.cdtfa988Cents+x.stateLifelineAdministration988Cents

def fundingReview := "Supply the action date and reconcile 988 refunds and administration charges."

def fundingRun (x : EmergencyAccounts) : Outcome AccountFlow :=
  let added := decide (20260918 ≤ x.action.stamp)
  recordWhen (x.action.year ≥ 2025) (x.action.valid && prior988 x ≤ x.paid988Cents) fundingReview
    ⟨x.paid911Cents,x.paid988Cents,added,mayPay911 x,x.paid988Cents-prior988 x,added⟩

def fundingLaw (x : EmergencyAccounts) : Outcome AccountFlow → Prop :=
  recordLaw (2025 ≤ x.action.year) (prior988 x ≤ x.paid988Cents ∧ x.action.valid) fundingReview fun a =>
    a.cdtfaTransfersToEmergencyTelephoneNumberAccountCents = x.paid911Cents ∧
    a.cdtfaTransfersTo988CrisisServicesFundCents = x.paid988Cents ∧
    (a.permitted911Purpose ↔ authorized911 x) ∧
    a.remainderUnderGov53123_4Cents =
       x.paid988Cents-x.cdtfa988Cents-x.stateLifelineAdministration988Cents-x.refund988Cents ∧
    (a.disburse988RemainderToDHCSAlongWithOES ↔ 20260918 ≤ x.action.stamp) ∧
    a.consultOnRegulationsAndReportAnnuallyOn988ToDHCSAlongWithOES = a.disburse988RemainderToDHCSAlongWithOES

theorem funding_agrees (x : EmergencyAccounts) (y : Outcome AccountFlow) :
    fundingRun x = y ↔ fundingLaw x y := by
  apply record_agrees
  · simp
  · simp [and_comm]
  · rintro ⟨a,b,c,e,f,g⟩
    simp only [AccountFlow.mk.injEq,←expenditure_agrees]
    rw [bool_equivalence _ e,bool_equivalence _ g]
    simp [prior988]
    grind

def emergencyFunding : Rule := rule fundingLaw fundingRun funding_agrees
  ⟨⟨2025,11,1⟩,410000,80000,1200,1300,500,.localIncrement,true,.incremental,true,true,false⟩

end TaxLaw.CheckCalifornia.Amendment
