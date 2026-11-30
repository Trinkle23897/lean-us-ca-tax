import TaxLaw.DeficiencySuspensions
import TaxLaw.ContestedDeficiency
import TaxLaw.ChangeAcrossReturnYears
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure TradeIncomeStated where
  requiredToReport : Bool
  goodsOrServicesReceiptsOrAccrualsCents : Nat
  costOfSalesOrServicesCents : Nat
  deriving Repr, ToJson, FromJson
structure OmittedIncomeItem where
  properlyIncludableCents : Nat
  disclosedInReturnOrAttachment : Bool
  natureAndAmountAdequatelyDescribed : Bool
  deriving Repr, ToJson, FromJson
structure MisstatedBasis where
  shownUnrecoveredCostOrBasisCents : Nat
  actualCostOrBasisCents : Nat
  reductionInStatedGrossCents : Nat
  deriving Repr, ToJson, FromJson
structure IncomeOmission where
  otherGrossStatedCents : Nat
  business : List TradeIncomeStated
  nonbasis : List OmittedIncomeItem
  basis : List MisstatedBasis
  deriving Repr, ToJson, FromJson
def reportableTradeGross (x : IncomeOmission) :=
  ((x.business.filter (·.requiredToReport)).map (·.goodsOrServicesReceiptsOrAccrualsCents)).sum
def itemDisclosed (x : OmittedIncomeItem) :=
  x.disclosedInReturnOrAttachment && x.natureAndAmountAdequatelyDescribed
def actualBasisReduction (x : MisstatedBasis) :=
  min x.reductionInStatedGrossCents (x.shownUnrecoveredCostOrBasisCents-x.actualCostOrBasisCents)
def measureOmission (x : IncomeOmission) : Remedy.Missing :=
  ⟨x.otherGrossStatedCents + reportableTradeGross x,
   (x.nonbasis.map (·.properlyIncludableCents)).sum,
   ((x.nonbasis.filter itemDisclosed).map (·.properlyIncludableCents)).sum,
   (x.basis.map actualBasisReduction).sum,0,false⟩
def sixYearOmission (x : IncomeOmission) := Remedy.years false (measureOmission x) == 6
def basisChangesWindow (x : IncomeOmission) :=
  sixYearOmission x && !sixYearOmission {x with basis := []}
theorem omission_exceeds_quarter (x : IncomeOmission) :
    sixYearOmission x ↔ 4 * Remedy.omission (measureOmission x) >
       x.otherGrossStatedCents + reportableTradeGross x := by
  simp [sixYearOmission, Remedy.years, measureOmission]

structure WrittenAdditionalTax where
  received : Date
  signedByTaxpayer : Bool
  amendedReturn : Bool
  reportRequired18622 : Bool
  sameYearAdditionalTaxShownCents : Nat
  deriving Repr, ToJson, FromJson
structure AssessmentFacts where
  dates : IncomeEventDate
  asOf : Date
  requiredReturn : Bool
  returnExtensionThrough : Option Date
  -- Actual filing in dates is this taxpayer's own return.
  returnOfIncomeSourceFiledOn : Option Date
  filedAsExempt23772 : Option Date
  goodFaithBeliefExempt : Bool
  laterHeldTaxableForSameYear : Bool
  falseOrFraudulent : Bool
  intentToEvade : Bool
  omitted : IncomeOmission
  title11ProhibitedMailing : List PendingPeriod
  subpoenas : List TaxSubpoena
  signedAdmission : Option WrittenAdditionalTax
  amountInExcessOfOriginalOrAmendedReturn : Bool
  consent : Option LimitationConsents
  holidayClosures : Option (List Date)
  deriving Repr, ToJson, FromJson
def eligibleExemptFiling (q : AssessmentFacts) :=
  q.goodFaithBeliefExempt && q.laterHeldTaxableForSameYear && q.filedAsExempt23772.isSome
def taxpayerReturnOn (q : AssessmentFacts) : Option Date :=
  let exempt := if eligibleExemptFiling q then q.filedAsExempt23772 else none
  match q.dates.actualFiled,exempt with
  | some d,some e => some (if e.stamp < d.stamp then e else d)
  | none,e => e
  | d,none => d
theorem source_return_does_not_start_clock (q : AssessmentFacts) (other : Option Date) :
    taxpayerReturnOn {q with returnOfIncomeSourceFiledOn := other} = taxpayerReturnOn q := rfl
def assessmentAnchor (q : AssessmentFacts) :=
  assessedFilingDate {q.dates with actualFiled := taxpayerReturnOn q, timingSection := 19057}
def failureToFile (q : AssessmentFacts) :=
  let due := Remedy.withConsent q.dates.statutoryDueIgnoringExtensions q.returnExtensionThrough
  q.requiredReturn && (taxpayerReturnOn q).isNone &&
    (withClosures due q.holidayClosures).any (fun d => d.stamp < q.asOf.stamp)
def absenceOrFraud (q : AssessmentFacts) :=
  failureToFile q || ((taxpayerReturnOn q).isSome && q.falseOrFraudulent && q.intentToEvade)
def bankruptcyBansMailNow (q : AssessmentFacts) :=
  q.title11ProhibitedMailing.any (fun p => proceedingPending p q.asOf)
def clockFactsUsable (q : AssessmentFacts) :=
  q.asOf.valid && q.dates.periodEnding.valid && q.dates.statutoryDueIgnoringExtensions.valid &&
    q.returnExtensionThrough.all Date.valid && q.dates.actualFiled.all (fun d => d.valid && d.stamp ≤ q.asOf.stamp) &&
    q.filedAsExempt23772.all (fun d => d.valid && d.stamp ≤ q.asOf.stamp) &&
    q.signedAdmission.all (·.received.valid) &&
    q.title11ProhibitedMailing.all validPendingPeriod && q.subpoenas.all validSubpoena
def effectiveMailStops (q : AssessmentFacts) :=
  q.title11ProhibitedMailing.filterMap (fun ban => suspensionUntil ban 60 q.asOf) ++
    q.subpoenas.flatMap (fun s => subpoenaIntervals s q.asOf)
def fourYearNotice (q : AssessmentFacts) : Option Remedy.Expiry := do
  guard (clockFactsUsable q)
  if absenceOrFraud q then return .noGeneralLimit
  guard (!q.falseOrFraudulent)
  let filed ← assessmentAnchor q
  return stayedLimit filed (Procedure.months filed 48) (effectiveMailStops q)
def additionalTaxDate (q : AssessmentFacts) : Option Date := do
  guard (q.dates.returnDuty == .individualPart10 || q.dates.returnDuty == .corporatePart11)
  let w ← q.signedAdmission
  guard (w.received.valid && w.received.stamp ≤ q.asOf.stamp && w.signedByTaxpayer &&
    !w.amendedReturn && !w.reportRequired18622 && w.sameYearAdditionalTaxShownCents > 0)
  return w.received
def lastSixtyAdmission (q : AssessmentFacts) : Option Date := do
  let .finite nominal ← fourYearNotice q | none
  let last ← withClosures nominal q.holidayClosures
  let got ← additionalTaxDate q
  guard (Remedy.lastAdmission last got)
  return California.Statute.plusDays 60 got
def finiteConsent (q : AssessmentFacts) (deadline : Date) : Option Date := do
  let some agreements := q.consent | return deadline
  guard (agreements.claim.returnAccount.filedOn == taxpayerReturnOn q &&
     agreements.duty == q.dates.returnDuty && agreements.periodEnd == q.dates.periodEnding &&
     agreements.claim.returnAccount.unextendedDue == q.dates.statutoryDueIgnoringExtensions &&
     agreements.claim.eventDate == q.asOf)
  let result ← resultOfConsents {agreements with furtherNpaLimits := deadline :: agreements.furtherNpaLimits}
  return result.assessmentEnd
def preOmissionDay (q : AssessmentFacts) : Option Date := do
  let .finite first ← fourYearNotice q | none
  let d := if q.amountInExcessOfOriginalOrAmendedReturn then
      Remedy.withConsent first (lastSixtyAdmission q) else first
  finiteConsent q d
-- SB 711 §67 and RTC §18415(c). When only a basis overstatement
-- triggers the added years, avoid assuming revival of an expired period.
def basisTransitionUnresolved (q : AssessmentFacts) :=
  basisChangesWindow q.omitted &&
    (q.asOf.stamp < 20251001 || (preOmissionDay q).any (fun d => d.stamp < 20251001))
def sixYearDay (q : AssessmentFacts) : Option Date := do
  guard (clockFactsUsable q && sixYearOmission q.omitted && !basisTransitionUnresolved q)
  let filed ← assessmentAnchor q
  return Procedure.months filed 72
def longerAssessment (q : AssessmentFacts) : Option Remedy.Expiry := do
  let ordinary ← fourYearNotice q
  let .finite _ := ordinary | return ordinary
  guard (!basisTransitionUnresolved q)
  let limit ← preOmissionDay q
  let longer := Remedy.withConsent limit (sixYearDay q)
  -- Reconsider timely consents in the longer §19058 window.
  let afterAgreement ← finiteConsent q longer
  let observed ← withClosures afterAgreement q.holidayClosures
  return .finite observed

def omissionExample : IncomeOmission :=
  ⟨2000000,[⟨true,6000000,4000000⟩,⟨false,400000,0⟩],
     [⟨2000000,false,false⟩,⟨300000,true,true⟩],[⟨20001,20000,1⟩]⟩
def npaFacts : AssessmentFacts :=
  ⟨⟨.corporatePart11,⟨2021,12,31⟩,⟨2022,4,15⟩,some ⟨2022,3,11⟩,
    ⟨2022,4,15⟩,⟨2022,4,15⟩,19057⟩,
    ⟨2026,4,1⟩,true,none,none,none,false,false,false,false,omissionExample,
    [],[],some ⟨⟨2026,4,1⟩,true,false,false,50000⟩,true,none,none⟩
def pausedNoticeExample : AssessmentFacts :=
  {npaFacts with
     omitted := {omissionExample with basis := []}
     title11ProhibitedMailing := [⟨⟨2025,7,1⟩,some ⟨2025,7,10⟩⟩]
     subpoenas := [subpoenaExample.subpoena]}
theorem strict_omission_and_bankruptcy :
    ¬sixYearOmission {omissionExample with basis := []} ∧
    longerAssessment npaFacts = some (.finite ⟨2028,4,15⟩) ∧
    lastSixtyAdmission npaFacts = some ⟨2026,5,31⟩ ∧
    longerAssessment pausedNoticeExample = some (.finite ⟨2026,6,24⟩) ∧
    fourYearNotice {pausedNoticeExample with title11ProhibitedMailing := [⟨⟨2025,7,1⟩,none⟩]} =
      some .awaitsInformation := by decide +kernel
end TaxLaw.StateProcedureLaw
