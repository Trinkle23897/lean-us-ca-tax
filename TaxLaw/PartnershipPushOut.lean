import TaxLaw.ReadingEveryParagraph
import TaxLaw.ImputedUnderpayments
import TaxLaw.PartnersAndStatements
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

-- Preserve signed corrections. A change to a loss or credit carried
-- forward can reduce tax in an intervening year. Year labels refer
-- to the partner's tax years, including fiscal years.
structure AffectedYear where
  year : Nat
  originalChapter1Cents : Int
  recomputedChapter1Cents : Int
  due : Date
  deriving Repr,ToJson,FromJson

def differenceOnReturn (y : AffectedYear) := y.recomputedChapter1Cents - y.originalChapter1Cents

structure PushOut where
  noticeOfFinalAdjustment : Date
  election : Option Date
  finalDetermination : Date
  suppliedToIRSAndAllReviewedPartners : Option Date
  applicableClosures : List Date
  prescribedMannerSatisfied : Bool
  revokedWithIRSConsent : Bool
  owner : BbaPartner
  tierElectedOut : Bool
  tierPushesFurther : Bool
  auditedExtendedAdjustmentReturnDue : Date
  ownerLedger : List AdjustmentLedger
  modificationsPermitted : Bool
  affected : AffectedYear
  additionalYears : List AffectedYear
  yearOfStatement : Nat
  shortTermRateBps : Nat
  deriving Repr,ToJson,FromJson

def lastByDays (start : Date) (count : Nat) (closed : List Date) : Option Date :=
   if !start.valid then none else finalDue (some (California.Statute.plusDays count start)) closed

def filedWithin (first : Date) (last filed : Option Date) :=
  first.valid && last.any fun e => e.valid &&
   filed.any fun s => s.valid && first.stamp≤s.stamp && s.stamp≤e.stamp

def elected6226 (p : PushOut) :=
  p.prescribedMannerSatisfied && !p.revokedWithIRSConsent &&
    filedWithin p.noticeOfFinalAdjustment (lastByDays p.noticeOfFinalAdjustment 45 p.applicableClosures) p.election
def delivered6226 (p : PushOut) :=
  p.noticeOfFinalAdjustment.stamp ≤ p.finalDetermination.stamp &&
    filedWithin p.finalDetermination (lastByDays p.finalDetermination 60 p.applicableClosures)
      p.suppliedToIRSAndAllReviewedPartners
def effectivePush (p : PushOut) := elected6226 p && delivered6226 p
def passThroughTier : BbaPartner → Bool
 | .smallCorporation .. | .partnership => true
 | _ => false

def intervening (q : PushOut) :=
  q.additionalYears.filter fun s => q.affected.year<s.year && s.year<q.yearOfStatement
def usableYears (q : PushOut) :=
  let years := (intervening q).map (·.year)
  q.affected.year≤q.yearOfStatement && years.length==years.eraseDups.length
def taxChangeFromAttributes (q : PushOut) := ((intervening q).map differenceOnReturn).sum
def partnerChange (q : PushOut) := differenceOnReturn q.affected + taxChangeFromAttributes q
def tierPayment (q : PushOut) (r : RateYear) :=
  if effectivePush q && passThroughTier q.owner && !q.tierPushesFurther
  then imputed r ⟨false,q.modificationsPermitted,true⟩ q.ownerLedger else 0

theorem tier_election_ignored (q : PushOut) (r : RateYear) :
   tierPayment {q with tierElectedOut := true} r=tierPayment {q with tierElectedOut := false} r := rfl

structure AdministrativeChange where
  auditApplies : Bool
  filed : Date
  unextendedDue : Date
  request : Date
  administrativeNotice : Option Date
  sameDayRequestPrecededNotice : Bool
  holidays : List Date
  fileYear : Nat
  ledger : List AdjustmentLedger
  rates : RateYear
  applicableModifications : Bool
  partnersElected : Bool
  shortTermRateBps : Nat
  deriving Repr,ToJson,FromJson

def requestDeadline (a : AdministrativeChange) :=
  if a.filed.valid && a.unextendedDue.valid then
     finalDue (some (Procedure.months (laterListing a.filed a.unextendedDue) 36)) a.holidays
  else none

def afterNotice (a : AdministrativeChange) :=
   a.administrativeNotice.any (fun n => n.stamp<a.request.stamp ||
      (n.stamp==a.request.stamp && !a.sameDayRequestPrecededNotice))

def aarAllowed (a : AdministrativeChange) :=
   a.auditApplies && a.administrativeNotice.all (·.valid) && !afterNotice a &&
     filedWithin a.filed (requestDeadline a) (some a.request)
def imputedOnRequest (a : AdministrativeChange) :=
   imputed a.rates ⟨false,a.applicableModifications,true⟩ a.ledger
def sendToPartners (a : AdministrativeChange) := a.partnersElected || imputedOnRequest a==0

theorem zero_pushes_out (a : AdministrativeChange) (h : imputedOnRequest a=0) :
   sendToPartners a := by simp [sendToPartners,h]

def statementSent (day : Nat) : PushOut :=
  ⟨⟨2027,4,5⟩,some ⟨2027,5,day⟩,⟨2027,7,6⟩,some ⟨2027,8,1⟩,[],true,false,.individual,
     false,false,⟨2028,9,15⟩,[],false,⟨2025,100000,130000,⟨2026,4,15⟩⟩,
     [⟨2026,70000,58000,⟨2027,4,15⟩⟩],2027,400⟩

theorem push_by_day_forty_five :
   effectivePush (statementSent 20) ∧ ¬effectivePush (statementSent 21) ∧
    partnerChange (statementSent 20)=18000 := by decide +kernel
end TaxLaw.HouseholdCreditsLaw
