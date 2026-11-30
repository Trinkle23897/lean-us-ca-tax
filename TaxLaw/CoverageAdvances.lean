import TaxLaw.HistoricalHealthClaim
import TaxLaw.DatedPayments

namespace TaxLaw.BusinessCreditsLaw
open California (Date)
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure EligibilityLetter where
  issued : Date
  inEffectAndWritten : Bool
  laborOrAuthority : Bool
  pbgcOrAuthority : Bool
  tradeAdjustmentCobra : Bool
  officeContact : Bool
  stateOptions : Bool
  notice63Days : Bool
  prescribedInformation : Bool
  deriving Repr, ToJson, FromJson

def letterComplete (x : EligibilityLetter) :=
  x.issued.valid && x.inEffectAndWritten && x.officeContact && x.stateOptions &&
    (!x.tradeAdjustmentCobra || x.notice63Days) && x.prescribedInformation

def certificationApplies (x : EligibilityLetter) (m : HctcMonth) :=
  letterComplete x &&
    match m.status with
    | .pbgc _ => x.pbgcOrAuthority
    | .formerSpouse _ | .survivingSpouse _ | .survivorOrTheirClaimant _ =>
      x.pbgcOrAuthority || x.laborOrAuthority
    | other => x.laborOrAuthority && (coveredByTrade other || coveredByAlternative other)

structure AdvanceProgram where
  coverage : CoverageYear
  certificate : EligibilityLetter
  firstPaidMonth : Option Date
  applicableNationalGrant : Nat
  underlyingEligibilityAndLetterPeriodsVerified : Bool
  deriving Repr, ToJson, FromJson

def advanceProgramKnown (x : AdvanceProgram) :=
  coverageKnown x.coverage && x.underlyingEligibilityAndLetterPeriodsVerified &&
    x.firstPaidMonth.all (fun d => d.valid && d.day == 1 && 20160629 < d.stamp &&
      d.year ≤ 2021 && d.stamp ≥ x.certificate.issued.stamp)
def advanceMonths (x : AdvanceProgram) :=
  (qualifyingMonths x.coverage).filter (certificationApplies x.certificate)
def priorMonths7527 (x : AdvanceProgram) :=
  (advanceMonths x).filter fun m => m.first.stamp > 20160629 &&
    x.firstPaidMonth.any (fun first => m.first.stamp < first.stamp)
def coverageAtRate (x : AdvanceProgram) (months : List HctcMonth) :=
  DRD.ratio 29 40 ((months.map (monthPremium · x.coverage.bothEligibleMfs)).sum)
def advanceLimit (x : AdvanceProgram) :=
  if !advanceProgramKnown x || x.coverage.year ≥ 2022 then 0
  else min (fullHctc x.coverage) (coverageAtRate x (advanceMonths x))
def retroPayment (x : AdvanceProgram) :=
  min (advanceLimit x) (coverageAtRate x (priorMonths7527 x)-x.applicableNationalGrant)
def advanceProgramRows (x : AdvanceProgram) : CreditRows :=
  let y := x.coverage
  let c := x.certificate
  let k := advanceProgramKnown x
  let certificate := letterComplete c
  let applies := k && certificate && y.year < 2022
  let retro := applies && x.firstPaidMonth.isSome
  [[clause True False (.date ⟨2016,6,29⟩),money (k && y.year ≥ 2022) 0],
   [money k (advanceLimit x),money k (advanceLimit x-y.advances7527),
    requireReview (!k || y.advances7527 > advanceLimit x) "Check certification periods, eligible months and payments already made."],
   [countWhen applies (advanceMonths x).length],
   [clause c.inEffectAndWritten (!certificate) (.date c.issued)],
   [note (applies && c.laborOrAuthority) "Labor or designated authority certifies TAA status."],
   [note (applies && c.pbgcOrAuthority) "PBGC or designated authority certifies pension eligibility."],
   [note certificate "Required letter contents present."],
   [note c.officeContact "State assistance office name, address and phone."],
   [note c.stateOptions "Qualifying state coverage options listed."],
   [clause (certificate && c.tradeAdjustmentCobra) False (.date (California.Statute.plusDays 7 c.issued)),
    countWhen (certificate && c.tradeAdjustmentCobra) 63],
   [money retro (retroPayment x)],
   [countWhen retro (priorMonths7527 x).length],
   [clause retro False (.date (x.firstPaidMonth.getD c.issued))],
   [money retro x.applicableNationalGrant, money retro (retroPayment x)]]

theorem retro_in_annual_cap (x : AdvanceProgram) : retroPayment x ≤ advanceLimit x :=
  Nat.min_le_left _ _
theorem closed_advance (x : AdvanceProgram) (late : 2022 ≤ x.coverage.year) :
    advanceLimit x = 0 ∧ retroPayment x = 0 := by simp [advanceLimit,retroPayment,late]

def priorPremium : AdvanceProgram :=
  let c := EligibilityLetter.mk ⟨2021,2,15⟩ true true false true true true true true
  ⟨{(tradeFamily 2021) with advances7527 := 0},c,some ⟨2021,3,1⟩,200,true⟩

/-- Per certified person. A positive entry represents entitlement,
    which can differ from cash receipts in the reporting year. -/
structure HctcReporting where
  year : Nat
  monthlyCents : List Nat
  prescribedFormat : Bool
  identityAddressAndTin : Bool
  otherPrescribedInformation : Bool
  providerAndPhoneOnStatement : Bool
  statementReflectsReturn : Bool
  certifiedIndividualAndMonthlyAmountsConfirmed : Bool
  deriving Repr, ToJson, FromJson

def entitlementMonths (x : HctcReporting) := (x.monthlyCents.filter (· > 0)).length
def providerStatement (x : HctcReporting) : Date := ⟨x.year+1,1,31⟩
def reportingKnown (x : HctcReporting) :=
  x.certifiedIndividualAndMonthlyAmountsConfirmed && x.monthlyCents.length == 12 && (providerStatement x).valid
def providerReturnDue (x : HctcReporting) := reportingKnown x && entitlementMonths x > 0

def healthReturnRows (x : HctcReporting) : CreditRows :=
  let a := providerReturnDue x
  let complete := x.prescribedFormat && x.identityAddressAndTin && x.otherPrescribedInformation
  [[note a "File by the prescribed date for each certified person.",
    requireReview (!reportingKnown x) "Verify monthly entitlement, provider and reporting year."],
   [clause a (!complete) (.instruction "Return in prescribed form with required contents.")],
   [note (a && x.prescribedFormat) "Form 1099-H."],
   [clause a False (.cents x.monthlyCents.sum)],
   [requireReview (a && !x.identityAddressAndTin) "Include recipient name, address and TIN."],
   [countWhen a (entitlementMonths x)],
   note a "Report the amount for each month." :: x.monthlyCents.map (fun cents => clause a False (.cents cents)),
   [requireReview (a && !x.otherPrescribedInformation) "Include other prescribed information."],
   [note a "Furnish a written recipient statement."],
   [requireReview (a && !x.providerAndPhoneOnStatement) "Include provider name, address and contact phone."],
   [requireReview (a && !x.statementReflectsReturn) "Include required return information for the recipient."],
   [clause a False (.date (providerStatement x)),note a "Apply weekend, holiday and extension rules to the statutory date."]]

def providerLedger : HctcReporting := ⟨2021,0::52500::List.replicate 10 0,true,true,true,true,true,true⟩
theorem retro_reduced_by_grant :
    retroPayment priorPremium = 525 ∧ providerReturnDue providerLedger = true ∧
    retroPayment {priorPremium with certificate := {priorPremium.certificate with notice63Days := false}} = 0 := by
  decide +kernel

inductive HctcProcedure where
  | historicalAdvance (x : AdvanceProgram)
  | providerStatement (x : HctcReporting)
  deriving Repr, ToJson, FromJson

def hctcProcedurePlan : HctcProcedure → Plan CreditEffect
  | .historicalAdvance x => ⟨"US:7527",advanceProgramRows x⟩
  | .providerStatement x => ⟨"US:6050T",healthReturnRows x⟩
abbrev priorPremiumRule := readPlan hctcProcedurePlan
theorem priorPremium_cases (k : String) (x : HctcProcedure) (v : Judgments CreditEffect) :
    resolve (priorPremiumRule k) x = some v ↔ permits (priorPremiumRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.BusinessCreditsLaw
