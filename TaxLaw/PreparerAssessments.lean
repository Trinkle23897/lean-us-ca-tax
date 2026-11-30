import TaxLaw.MarketEntries
import TaxLaw.AssessmentPriorities
import TaxLaw.ThirdPartyCharges
import TaxLaw.PreparerDuties
import TaxLaw.SmallTender
import TaxLaw.SanctionNotice

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for Preparers.Promoted
namespace PreparerAppraisals
deriving instance Repr, ToJson, FromJson for Preparers.Appraisal
end PreparerAppraisals
deriving instance Repr, ToJson, FromJson for Preparers.Energy
inductive SubmissionKind where
  | absent | taxReturn | partnershipReport | lien | levy | installments | offer | tao
  deriving Repr, DecidableEq, ToJson, FromJson
inductive AgentPenaltyLimit where
  | ordinary | reckless | duty | value | supplier
  deriving Repr, DecidableEq, ToJson, FromJson
structure PreparerFile where
  filed : California.Date
  paid : California.Date
  limitKind : AgentPenaltyLimit
  position : Preparers.Position
  appraisal : Preparers.Appraisal
  supplier : Preparers.Energy
  promoted : Preparers.Promoted
  assisted : Preparers.Aided
  causedOrKnowinglyAllowedSubordinate : Bool := false
  duties : Preparers.Failures
  submission : SubmissionKind := .absent
  cannotTestOrFaciallyWrong : Bool := false
  listed : Bool := false
  delayPurpose : Bool := false
  daysToWithdraw : Option Nat := none
  reduced : Nat := 0
  -- Nonexcepted instances for a single calendar year.
  misuses : Nat := 0
  identityCrime : Nat := 0
  notice : Sanctions.Action
  assessmentDispute : Preparers.Dispute
  deriving Repr, ToJson, FromJson
def documentAid (x : PreparerFile) : Preparers.Aided :=
  {x.assisted with advisedPreparedOrProcured := x.assisted.advisedPreparedOrProcured || x.causedOrKnowinglyAllowedSubordinate}
/-- Filing years. IRS tax-preparer penalties and Rev. Proc. 2024-40 §2.55. -/
def preparerFee (f : Preparers.Failures) (year : Nat) :=
  if year == 2026 then Preparers.fee true f else
  if year != 2025 then none else
  let n := f.remainingViolationsThisYearAfterCauseOrBankExclusion
  some (if f.kind == .check || f.kind == .diligence then 635*n else min (60*n) 31500)
structure ProfessionalBill where
  ordinaryCents : Nat
  additionalCents : Nat
  promotionCents : Nat
  assistanceDollars : Nat
  frivolousDollars : Nat
  dutyDollars : Option Nat
  caDutyDollars : Option Nat
  statePosition : Option Preparers.Assessment
  disclosuresDollars : Nat
  energyCents : Nat
  appraisalCents : Nat
  stateAppraisalCents : Nat
  assessBy : Option California.Date
  refundBy : Option California.Date
  contest : Option Preparers.TwoVenues
  notice : Option Sanctions.Notice
  stateNotice : Option Sanctions.Notice
  deriving Repr, DecidableEq, ToJson
def preparerConsequences (x : PreparerFile) : ProfessionalBill :=
  let aid := Preparers.forDocument (documentAid x)
  let (promo,ordinary,additional) := Preparers.incidental (aid > 0) x.position x.promoted
  let s := x.submission
  let returned := s == .taxReturn || s == .partnershipReport
  let fee := Preparers.frivolousFee ⟨returned,x.cannotTestOrFaciallyWrong,s != .absent,
    x.listed || x.delayPurpose,x.daysToWithdraw,x.reduced⟩
  let period := if x.limitKind == .supplier then 72 else 36
  let assess := if x.limitKind == .reckless then none else some (Procedure.months x.filed period)
  let special := x.position.finalDeterminationNoUnderstatement &&
    (x.limitKind == .reckless || x.limitKind == .ordinary)
  let refund := if special then none else some (Procedure.months x.paid period)
  let notice := if x.notice.coveredIncludingAdditionOrAdditionalAmount then some (Sanctions.noticeOf true x.notice) else none
  ⟨ordinary,additional,promo,aid,fee,preparerFee x.duties x.filed.year,Preparers.fee false x.duties,
   Preparers.stateClear x.position,Preparers.dataMisuse x.misuses x.identityCrime,
   Preparers.energyFee x.supplier,Preparers.improperValue true x.appraisal,Preparers.improperValue false x.appraisal,
   assess,refund,(Preparers.dispute x.assessmentDispute).toOption,notice,(Sanctions.approvalPair x.notice).toOption.map (·.ftb)⟩
def judgePreparerFile (x : PreparerFile) : Option ProfessionalBill := do
  guard (x.filed.valid && x.paid.valid && x.appraisal.filedOn.valid && x.supplier.issued.valid)
  return preparerConsequences x
def ordinaryFiling : PreparerFile :=
  { filed := ⟨2026,4,15⟩, paid := ⟨2026,5,20⟩, limitKind := .ordinary,
    position := Preparers.prepared 3000 false,
    appraisal := ⟨⟨2026,4,15⟩,true,true,false,400,20000⟩,
    supplier := ⟨⟨2025,12,31⟩,true,true,true,50001,1000000,30000,false⟩,
    promoted := ⟨true,false,3000,true,201,100,true,0⟩, assisted := ⟨false,false,true,true,false,true⟩,
    duties := ⟨.copy,526⟩, submission := .levy, listed := true, daysToWithdraw := some 30,
    misuses := 45, identityCrime := 60, notice := Sanctions.manual true false,
    assessmentDispute := Preparers.deposit 1500 true }
def assistedFiling := {ordinaryFiling with causedOrKnowinglyAllowedSubordinate := true}
def laterCertification :=
  {ordinaryFiling with limitKind := .supplier, supplier := {ordinaryFiling.supplier with issued := ⟨2026,1,1⟩}}
theorem aiding_excludes_overlapping_penalties (x : PreparerFile) (h : Preparers.forDocument (documentAid x) > 0) :
    (preparerConsequences x).ordinaryCents = 0 ∧ (preparerConsequences x).additionalCents = 0 ∧
    (preparerConsequences x).promotionCents = 0 := by
  simp [preparerConsequences, Preparers.incidental, h]
theorem actual_filing_year_controls_preparer_fee :
    preparerFee ⟨.copy,526⟩ 2025 = some 31500 ∧ preparerFee ⟨.copy,526⟩ 2026 = some 32500 ∧
    (preparerConsequences ordinaryFiling).energyCents = 0 ∧
    (preparerConsequences laterCertification).energyCents = 500000 := by decide +kernel
theorem specified_withdrawal_boundary :
    (preparerConsequences ordinaryFiling).frivolousDollars = 0 ∧
    (preparerConsequences {ordinaryFiling with daysToWithdraw := some 31}).frivolousDollars = 5000 :=
  by decide +kernel

def preparedPositionRows (x : PreparerFile) : TradeRows :=
  let v := preparerConsequences x
  let p := x.position
  let q := x.assessmentDispute
  let owing := v.ordinaryCents > 0
  let reckless := v.additionalCents > 0
  let stay := v.contest.any (·.us.protectionHere)
  let hold (b : Bool) := traceIf (b && stay) "Stay of levy and court collection"
  let toll (b : Bool) := traceIf (b && stay) "Toll §6502"
  let last := v.contest.bind (·.us.deadlineForSuitToPreserveStay)
  let deadline (b : Bool) := dateIf (b && last.isSome) (last.getD x.filed)
  let ok (b : Bool) := traceIf b "Applicable finding"

  List.flatten
    [List.replicate 4 [ratioIf owing v.ordinaryCents 100],
     [[ok (p.substantialAuthority && !p.adequateOrdinaryDisclosure && !p.shelterOrReportable)],
      [ok (p.adequateOrdinaryDisclosure && p.reasonableBasis && !p.shelterOrReportable)],
      [ok (p.shelterOrReportable && p.moreLikelySustainedReasonable)],
      [ok p.goodFaithAndCause],
      [ratioIf reckless v.additionalCents 100],
      [valueIf reckless 5000],
      [ratioIf reckless (75*p.feeIncome) 100]],
     List.replicate 4 [ratioIf reckless v.additionalCents 100],
     [[hold (q.role == .preparer)],
      [deadline (q.role == .preparer)],
      [toll (q.role == .preparer)],
      [traceIf p.finalDeterminationNoUnderstatement "Abate and refund without limitation"],
      [ok p.causedUnderstatementPayableOrExcessClaim],
      [checkIf true "§7701(a)(36)"]]]

def preparerFailureRows (x : PreparerFile) : TradeRows :=
  let v := preparerConsequences x
  let f := x.duties.kind
  let uncapped := f == .check || f == .diligence
  let fee (b : Bool) := valueIf (b && v.dutyDollars.isSome) (v.dutyDollars.getD 0 : Nat)

  List.flatten
    [[[fee (f == .copy)],
      [fee (f == .sign)],
      [fee (f == .identification)],
      [fee (f == .retain)]],
     List.replicate 4 [fee (f == .information)],
     [[fee (f == .check)]],
     List.replicate 4 [fee (f == .diligence)],
     [[fee true],
      [fee true],
      [valueIf (!uncapped) (if x.filed.year == 2025 then 31500 else 32500 : Nat)],
      [fee true]]]

def preparerLimitRows (x : PreparerFile) : TradeRows :=
  let v := preparerConsequences x

  List.flatten
    [[[traceIf true "Cumulative subject to coordination"],
      [traceIf true "No deficiency procedure"],
      [checkIf true "Regulated claim"],
      [dateIf v.assessBy.isSome (v.assessBy.getD x.filed), traceIf v.assessBy.isNone "Unlimited assessment"],
      [dateIf v.refundBy.isSome (v.refundBy.getD x.paid), traceIf v.refundBy.isNone "§6694(d)"]],
     List.replicate 3 [traceIf true "Includes §§6227 and 6226(b)(4)(A), refund and credit claims"]]

def promotionClaimRows (x : PreparerFile) : TradeRows :=
  let v := preparerConsequences x
  let y := x.promoted
  let ok (b : Bool) := traceIf b "Applicable finding"

  List.flatten
    [List.replicate 7 [ok y.organizingOrSalesActivity],
     [[ok y.knownOrReasonToKnowMaterialFalseBenefitClaim],
      [ok (y.materialAndDirectDeductionOrCreditLink && y.stated > 2*y.real)],
      [ratioIf (v.promotionCents > 0) v.promotionCents 100],
      [ok (y.materialAndDirectDeductionOrCreditLink && y.stated > 2*y.real)],
      [ok (y.stated > 2*y.real)],
      [ok y.materialAndDirectDeductionOrCreditLink],
      [valueIf (!y.knownOrReasonToKnowMaterialFalseBenefitClaim) y.grantedValuationWaiverForBasisAndFaith],
      [checkIf (v.assistanceDollars > 0) "§6701(f)"]]]

def aidedReturnRows (x : PreparerFile) : TradeRows :=
  let v := preparerConsequences x
  let z := documentAid x
  let active := v.assistanceDollars > 0
  let ok (b : Bool) := traceIf b "Applicable finding"

  List.flatten
    [[[valueIf active v.assistanceDollars],
      [ok z.advisedPreparedOrProcured],
      [ok z.useInMaterialMatterForeseeable],
      [ok z.knownWouldUnderstateOthersTax],
      [valueIf active v.assistanceDollars],
      [valueIf (active && !z.documentRelatesToCorporation) v.assistanceDollars],
      [valueIf (active && z.documentRelatesToCorporation) v.assistanceDollars],
      [ok z.samePersonTaxpayerPeriodOrEventAlreadyChargedOtherDocument]],
     List.replicate 4 [ok (x.causedOrKnowinglyAllowedSubordinate && !z.onlyMechanical)],
     [[traceIf active "Taxpayer consent immaterial"],
      [ok z.onlyMechanical]],
     List.replicate 3 [traceIf active "Exclude §§6694 and 6700 for same document"]]

def unfoundedReturnRows (x : PreparerFile) : TradeRows :=
  let v := preparerConsequences x
  let u := x.submission
  let returned := u == .taxReturn || u == .partnershipReport
  let ok (b : Bool) := traceIf b "Applicable finding"

  List.flatten
    [List.replicate 4 [valueIf returned v.frivolousDollars],
     [[ok (x.listed || x.delayPurpose)],
      [ok x.listed],
      [ok x.delayPurpose],
      [valueIf (!returned) v.frivolousDollars],
      [valueIf (!returned) v.frivolousDollars],
      [ok (x.listed || x.delayPurpose)],
      [ok x.listed],
      [ok x.delayPurpose],
      [valueIf (!returned) v.frivolousDollars],
      [ok (u == .lien || u == .levy)],
      [ok (u == .lien)],
      [ok (u == .levy)],
      [ok (u == .installments || u == .offer || u == .tao)],
      [ok (u == .installments)],
      [ok (u == .offer)],
      [ok (u == .tao)],
      [traceIf (!returned && x.daysToWithdraw.any (· ≤ 30)) "Timely withdrawal"],
      [checkIf x.listed "Prescribed list and reasonable basis"],
      [valueIf (x.reduced > 0) x.reduced],
      [valueIf (v.frivolousDollars > 0) v.frivolousDollars],
      [ok (u == .partnershipReport)]]]

def promoterSuitRows (x : PreparerFile) : TradeRows :=
  let v := preparerConsequences x
  let q := x.assessmentDispute
  let challenge := q.role != .preparer
  let stay := v.contest.any (·.us.protectionHere)
  let hold (b : Bool) := traceIf (b && stay) "Stay of levy and court collection"
  let toll (b : Bool) := traceIf (b && stay) "Toll §6502"
  let last := v.contest.bind (·.us.deadlineForSuitToPreserveStay)
  let deadline (b : Bool) := dateIf (b && last.isSome) (last.getD x.filed)

  [[traceIf challenge "Secretary bears burden"],
   [traceIf challenge "Deficiency procedure inapplicable"],
   [hold challenge],
   [deadline challenge],
   [toll challenge]]

def preparerDisclosureRows (x : PreparerFile) : TradeRows :=
  let v := preparerConsequences x

  List.flatten
    [List.replicate 3 [countIf true (x.misuses+x.identityCrime)],
     [[valueIf true v.disclosuresDollars],
      [valueIf (x.identityCrime > 0) 1000],
      [valueIf (x.identityCrime > 0) 1000],
      [valueIf (x.identityCrime > 0) 50000],
      [valueIf true v.disclosuresDollars],
      [checkIf true "§7216(b) exclusions before counting"],
      [traceIf true "No deficiency procedures"]]]

def assessmentConsentRows (x : PreparerFile) : TradeRows :=
  let notice := Sanctions.noticeOf true x.notice
  let ok (b : Bool) := traceIf b "Applicable finding"

  [[ok (x.notice.coveredIncludingAdditionOrAdditionalAmount && notice.noticeSufficientHere)],
   [traceIf (x.notice.coveredIncludingAdditionOrAdditionalAmount && notice.needsWrittenApproval) "Supervisor or designated official's written approval required"],
   [ok (Sanctions.excluded true x.notice)],
   [ok (x.notice.kind != .ordinary)],
   [ok x.notice.electronicallyAutomaticallyCalculated],
   [ok x.notice.coveredIncludingAdditionOrAdditionalAmount]]

def errantAppraisalRows (x : PreparerFile) : TradeRows :=
  let v := preparerConsequences x
  let a := x.appraisal
  let ok (b : Bool) := traceIf b "Applicable finding"
  let mis := a.foreseeUse && a.substantialOrGrossQualifyingMisstatement

  [[ratioIf (v.appraisalCents > 0) v.appraisalCents 100],
   [ok a.foreseeUse],
   [ok a.substantialOrGrossQualifyingMisstatement],
   [ratioIf (v.appraisalCents > 0) v.appraisalCents 100],
   [ratioIf (v.appraisalCents > 0) v.appraisalCents 100],
   [ratioIf mis (max 100000 (10*a.attributableUnderpayment) : Nat) 100],
   [ratioIf mis a.attributableUnderpayment 10],
   [valueIf mis 1000],
   [ratioIf mis (125*a.fees) 100],
   [ok a.establishedMoreLikelyProper]]

def energyCertificationRows (x : PreparerFile) : TradeRows :=
  let v := preparerConsequences x
  let e := x.supplier
  let ok (b : Bool) := traceIf b "Applicable finding"
  let exceeded := 100*e.understatement > min (5*e.taxRequired) 10000000

  List.flatten
    [[[traceIf (e.issued.year < 2026) "Certification precedes effective date"]],
     List.replicate 3 [ok (e.issued.year ≥ 2026 && e.coveredCertificationForeseeableUse)],
     List.replicate 3 [ok e.knowingOrNegligentMaterialErrorAsDefined],
     [[ok (e.disallowedApplicableCredit && exceeded)],
      [ratioIf true e.taxRequired 20],
      [valueIf true 100000],
      [ratioIf (v.energyCents > 0) v.energyCents 100],
      [ratioIf (v.energyCents > 0) v.energyCents 100],
      [ratioIf exceeded e.solelyDue 10],
      [valueIf exceeded 5000],
      [ok e.reasonableWithoutWillfulNeglect],
      [checkIf true "§7701(a)(52)"]]]

def professionalAssessmentsCalcRule (k : String) (x : PreparerFile) : Option (Resolution ProfessionalBill) := do
  guard (["US:6694","US:6695","US:6696","US:6700","US:6701","US:6702","US:6703","US:6713","US:6751","US:6695A","US:6695B"].contains k)
  let r ← judgePreparerFile x
  return .onlyWhen true r r

theorem professionalAssessmentsCalc_exact (k : String) (x : PreparerFile) (r : ProfessionalBill) :
    resolve (professionalAssessmentsCalcRule k) x = some r ↔ permits (professionalAssessmentsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ProfessionalAssessmentsQuestion where
  | preparedPosition (facts : PreparerFile)
  | preparerFailure (facts : PreparerFile)
  | preparerLimit (facts : PreparerFile)
  | promotionClaim (facts : PreparerFile)
  | aidedReturn (facts : PreparerFile)
  | unfoundedReturn (facts : PreparerFile)
  | promoterSuit (facts : PreparerFile)
  | preparerDisclosure (facts : PreparerFile)
  | assessmentConsent (facts : PreparerFile)
  | errantAppraisal (facts : PreparerFile)
  | energyCertification (facts : PreparerFile)
  deriving Repr, ToJson, FromJson

def professionalAssessmentsPlan : ProfessionalAssessmentsQuestion → Plan TradeEffect
  | .preparedPosition x => ⟨"US:6694",preparedPositionRows x⟩
  | .preparerFailure x => ⟨"US:6695",preparerFailureRows x⟩
  | .preparerLimit x => ⟨"US:6696",preparerLimitRows x⟩
  | .promotionClaim x => ⟨"US:6700",promotionClaimRows x⟩
  | .aidedReturn x => ⟨"US:6701",aidedReturnRows x⟩
  | .unfoundedReturn x => ⟨"US:6702",unfoundedReturnRows x⟩
  | .promoterSuit x => ⟨"US:6703",promoterSuitRows x⟩
  | .preparerDisclosure x => ⟨"US:6713",preparerDisclosureRows x⟩
  | .assessmentConsent x => ⟨"US:6751",assessmentConsentRows x⟩
  | .errantAppraisal x => ⟨"US:6695A",errantAppraisalRows x⟩
  | .energyCertification x => ⟨"US:6695B",energyCertificationRows x⟩

abbrev professionalAssessmentsRule := readPlan professionalAssessmentsPlan
theorem professionalAssessments_cases (k : String) (x : ProfessionalAssessmentsQuestion) (v : Judgments TradeEffect) :
    resolve (professionalAssessmentsRule k) x = some v ↔ permits (professionalAssessmentsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
