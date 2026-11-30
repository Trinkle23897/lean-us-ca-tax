import TaxLaw.RegulatingMachineReadableFiling
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive USChange where
 | finalIRSAssessment6203 | otherCompetentAuthority
 | usContractRenegotiated | filedFederalAmendment
 | partnershipTax18622_5c1
 deriving DecidableEq, Repr, ToJson, FromJson

structure AdjustmentNotice where
  event : USChange
  effective : Date
  individualPart10 : Bool
  /-- Signed increase per affected tax year. Check every year, never
      offset an increase with a decrease from another year. -/
  caTaxChanges : List Int
  ftbRequiresDifferentReportDay : Option Date
  firstAdequateNoticeByTaxpayer : Option Date
  firstAdequateNoticeByIRS : Option Date
  holidayClosures : List Date
  otherEnd19057or19058or19065 : Date
  otherEnd19306or19307or19308 : Date
  taxpayer19316Period : Option Date
  deriving Repr, ToJson, FromJson

def isAmended (c : AdjustmentNotice) := c.event == .filedFederalAmendment

def firstEffectiveReport (c : AdjustmentNotice) : Option Date :=
  let reasonable := fun (d : Date) => d.valid && d.stamp≥c.effective.stamp
  let personal := c.firstAdequateNoticeByTaxpayer.filter reasonable
  let federal := if isAmended c then none else c.firstAdequateNoticeByIRS.filter reasonable
  match personal,federal with
  | some a,some b => some (Succession.firstDate a b)
  | _,none => personal
  | none, _ => federal

def revisionBasis (q : AdjustmentNotice) : ReturnsData.Change :=
  ⟨if isAmended q then .filedFederalAmendment else .finalDetermination,q.effective,
   q.individualPart10,q.caTaxChanges.any (·>0),firstEffectiveReport q,q.otherEnd19057or19058or19065⟩

def changeToReport (q : AdjustmentNotice) :=
   q.effective.valid && q.event != .partnershipTax18622_5c1 && ReturnsData.mustAmend (revisionBasis q)

def authorityChange (q : AdjustmentNotice) :=
   q.event == .finalIRSAssessment6203 || q.event == .otherCompetentAuthority

def businessDayCA (q : AdjustmentNotice) (d : Date) := Returns.following d q.holidayClosures
def sixMonthEnd (q : AdjustmentNotice) := businessDayCA q (ReturnsData.byDate (revisionBasis q))

def reportChangeBy (c : AdjustmentNotice) :=
  if isAmended c then sixMonthEnd c else
    match c.ftbRequiresDifferentReportDay with
    | none => sixMonthEnd c
    | some d => businessDayCA c d

-- Distinguish the taxpayer's own deadline from the FTB assessment
-- period opened by a sufficient taxpayer or IRS notification.
def personallyOnTime (q : AdjustmentNotice) :=
   q.firstAdequateNoticeByTaxpayer.any (fun d => d.valid && q.effective.stamp≤d.stamp &&
      (reportChangeBy q).any (fun endDay => d.stamp≤endDay.stamp))

inductive AdjustmentLimit where
 | outside | review | anyTime | timely (d : Option Date) | late (d : Option Date)
 deriving Repr, ToJson, DecidableEq

def assessmentLimit (q : AdjustmentNotice) : AdjustmentLimit :=
  if !(changeToReport q && (isAmended q || authorityChange q)) then .outside
  else match firstEffectiveReport q, sixMonthEnd q with
  | _,none => .review
  | none,_ => .anyTime
  | some filed,some endDay =>
    if filed.stamp≤endDay.stamp then
      .timely (businessDayCA q (ReturnsData.claimUntil filed q.otherEnd19057or19058or19065))
    else .late (businessDayCA q (Procedure.months filed 48))

def authorityClaimEnd (q : AdjustmentNotice) :=
  ReturnsData.claimUntil q.effective q.otherEnd19306or19307or19308

def claimantEnd (q : AdjustmentNotice) :=
   let standard := authorityClaimEnd q
   let longer := q.taxpayer19316Period.getD standard
   if longer.stamp>standard.stamp then longer else standard

theorem separate_periods (q : AdjustmentNotice) (extra : Date) :
    authorityClaimEnd {q with taxpayer19316Period:=some extra} = authorityClaimEnd q ∧
    (claimantEnd q).stamp ≥ (authorityClaimEnd q).stamp := by
  refine ⟨rfl,?_⟩
  unfold claimantEnd
  dsimp only
  split <;> omega

theorem report_any_year (q : AdjustmentNotice) (v : q.effective.valid)
    (i : q.individualPart10) (p : q.event ≠ .partnershipTax18622_5c1) :
   changeToReport q ↔ ∃ t ∈ q.caTaxChanges, t>0 := by
     simp [changeToReport,v,i,p,ReturnsData.mustAmend,revisionBasis,List.any_eq_true]

def exampleCorrection : AdjustmentNotice :=
 ⟨.finalIRSAssessment6203,⟨2027,10,12⟩,true,[-1000,10],none,
    some ⟨2028,4,13⟩,some ⟨2028,4,12⟩,[],⟨2030,4,15⟩,⟨2030,4,15⟩,some ⟨2031,3,18⟩⟩

theorem agency_can_start_clock :
  personallyOnTime exampleCorrection=false ∧
  assessmentLimit exampleCorrection = .timely (some ⟨2030,4,15⟩) ∧
  assessmentLimit {exampleCorrection with event:=.filedFederalAmendment} = .late (some ⟨2032,4,13⟩) ∧
  assessmentLimit {exampleCorrection with caTaxChanges:=[0,-1]} = .outside :=
    by decide +kernel
end TaxLaw.CodeConstructionLaw
