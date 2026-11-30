import TaxLaw.ReadingEveryParagraph
import TaxLaw.FederalChangesInCalifornia
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

-- One 2025 reallocation to a nonfinancial C corporation from an
-- individual. Sources are determined outside the audit procedure.
-- Both statutes consume the same positive and negative entries.
structure PartnershipTransfer where
  transferredCents : Nat
  corporateCaliforniaShareCents : Nat
  approvedLowerRate : Bool
  dayOfSubmission : Option Nat
  electedOut : AuditElection
  push : Option PushOut
  corporateUnitary : Bool
  corporationAlreadyReportedAndPaidCalifornia : Bool
  californiaRequestOtherwiseValid : Bool
  dates : StateAuditDates
  deriving Repr,ToJson,FromJson

def transferLedger (t : PartnershipTransfer) : AdjustmentLedger :=
  let delta := Int.ofNat t.transferredCents
  ⟨[⟨delta,true,false,false⟩,⟨-delta,true,false,false⟩],false,
   {earningsMoved.relief with distributiveCents:=t.transferredCents}⟩

def federalTransfer (t : PartnershipTransfer) :=
  {reviewOfTransfer with
   ledgers:=[transferLedger t],submissionDayOfPeriod:=t.dayOfSubmission,
   irsApproved:=t.approvedLowerRate,effective6226:=t.push.any effectivePush}

def californiaTransfer (t : PartnershipTransfer) :=
  let f := {validEntityElection with
      elected6226:=(federalTransfer t).effective6226,properlyRequestedDifferent:=t.californiaRequestOtherwiseValid}
  let incoming := {corporationReceives t.corporateUnitary with
      federalChangeUnderStateLawCents:=Int.ofNat t.transferredCents,
      amended18622AndPaid:=t.corporationAlreadyReportedAndPaidCalifornia,
      properlySourcedOrApportionedCents:=Int.ofNat t.corporateCaliforniaShareCents}
  let negative := -Int.ofNat t.transferredCents
  let outgoing := {residenceGives with
      federalChangeUnderStateLawCents:=negative,properlySourcedOrApportionedCents:=negative,
      taxableUnder17041aOrCCents:=negative}
  {caTransferCase t.corporateUnitary with election:=f,shares:=[incoming,outgoing],dates:=t.dates}

structure AssessmentAtBothLevels where
  federalImputedBeforeElection : Nat
  federalEntity10000thCent : Nat
  californiaEntity10000thCent : Nat
  bothEntities10000thCent : Nat
  partnersAccountFederally : Bool
  stateChannel : TaxChannel
  unitaryPartnerMustAmend : Bool
  reportBy : Option Date
  stateAssessmentThrough : LastDay
  deriving Repr,ToJson,DecidableEq

def matchedAssessments (t : PartnershipTransfer) : AssessmentAtBothLevels :=
  let us := federalTransfer t
  let ca := californiaTransfer t
  let pre := reviewImputed us
  let federal := if us.effective6226 then 0 else pre
  let state := amountAtEntity ca
  ⟨pre,federal,state,federal+state,us.effective6226,stateChannel ca.election,
    t.corporateUnitary,sixMonthAudit t.dates,lastStateAudit t.dates⟩

def twoLevelRule (sectionId : String) (t : PartnershipTransfer) :
    Option (Resolution AssessmentAtBothLevels) :=
   let record := matchedAssessments t
   if (sectionId=="18622.5" || sectionId=="US:6225") && !optedOut t.electedOut &&
       t.corporateCaliforniaShareCents≤t.transferredCents && t.transferredCents>0
   then some (.onlyWhen true record record) else none

theorem entity_payments_sum (t : PartnershipTransfer) :
    (matchedAssessments t).bothEntities10000thCent=
       (matchedAssessments t).federalEntity10000thCent + (matchedAssessments t).californiaEntity10000thCent := rfl

def reassignIncome (unitary : Bool) : PartnershipTransfer :=
  ⟨1000000,500000,true,some 270,noOptOut,none,unitary,false,false,reportsAfterOctober 12⟩
def chooseStatePayment :=
  {reassignIncome false with push:=some (statementSent 20),californiaRequestOtherwiseValid:=true}

theorem entity_or_partner :
  (matchedAssessments (reassignIncome false)).bothEntities10000thCent=254200*10000 ∧
  (matchedAssessments (reassignIncome true)).bothEntities10000thCent=210000*10000 ∧
  (matchedAssessments chooseStatePayment).partnersAccountFederally ∧
  (matchedAssessments chooseStatePayment).bothEntities10000thCent=44200*10000 := by decide +kernel

theorem sameIncomeTransfer_cases (k : String) (x : PartnershipTransfer) (v : AssessmentAtBothLevels) :
    resolve (twoLevelRule k) x=some v ↔ permits (twoLevelRule k) x v :=
  prescribed_effect (twoLevelRule k) x v
end TaxLaw.HouseholdCreditsLaw
