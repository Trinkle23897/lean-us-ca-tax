import TaxLaw.ReadingEveryParagraph
import TaxLaw.ShareholderConsistency
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
def federalShareholder (q : CorporateYear) : Plan FilingFinding :=
  let active := q.s1361 && corporateCalendar q
  let e := q.k1
  let owner := active && e.ownershipAnyTimeInYear
  let item := owner && e.itemSoClassifiedByRegulation
  ⟨"US:6037",[
    [clause active False (.instruction "Report gross items and deductions, all owners and addresses, share counts at all times, cash and property distributions and dates, each owner's pro rata items and prescribed information. Treat a filed §6037 return as §6012 for chapter 66."),
     clause active False (.deadline (corpDay q (Returns.fifteenth q.ends 3)))],
    [clause owner False (.deadline q.filed),
     clause owner False (.instruction "Each shareholder at any time in the year gets the information prescribed by the Secretary.")],
    [clause item (mayDiffer e) (.instruction "Treat corporate item consistently.")],
    [clause item False (.condition (mayDiffer e))],
    [clause item False (.condition (e.corporateReturnFiled && e.treatmentPossiblyDiffers))],
    [clause item False (.condition (!e.corporateReturnFiled))],
    [clause item False (.condition (disclosed e))],
    [clause (item ∧ mayDiffer e) False .inconsistencyPermitted],
    [clause item False (.condition (scheduleReliance e))],
    [clause item False (.condition (e.agencySatisfiedConsistentWithOwnerSchedule))],
    [clause item False (.condition (e.electedScheduleReliance))],
    [clause item False (.condition (specialError e))],
    [clause item False (.condition (e.corporateReturnFiled && e.treatmentPossiblyDiffers))],
    [clause item False (.condition (!disclosed e))],
    [clause (item ∧ specialError e) False (.mathError "§6213(b)(1), without §6213(b)(2)")],
    [clause active False (.condition e.itemSoClassifiedByRegulation)],
    [clause (owner ∧ e.negligenceOrDisregard) False (.instruction "Apply chapter 68 subchapter A part II additions.")]]⟩
def stateShareholder (q : CorporateYear) : Plan FilingFinding :=
  let active := q.s1361 && stateCorporateRule q
  let e := q.k1
  let owner := active && e.ownershipAnyTimeInYear
  let item := owner && e.itemSoClassifiedByRegulation
  ⟨"18601",[
    [clause q.subjectCA11 False (.instruction "Report to FTB all facts required under Part 11."),
     clause (stateCorporateRule q) False (.deadline ((caNominalDate q).bind (corpDay q))),
     clause (q.chapter2or3WrongNetIncomeShownForSamePeriod ∧ q.filed.isSome) False (.instruction "Deem return filed for same period under correct chapter of Part 11.")],
    [clause (stateCorporateRule q ∧ q.cooperative24404) False (.deadline (corpDay q (Returns.fifteenth q.ends 9)))],
    [clause (stateCorporateRule q ∧ q.short24634FederalDue.isSome) False (.deadline q.short24634FederalDue)],
    [clause active False (.deadline (corpDay q (Returns.fifteenth q.ends 3)))],
    [clause owner False (.deadline q.filed),
     clause owner False (.instruction "Send each shareholder at any time during the year a copy of the return information.")],
    [clause active False (.instruction "Use shareholder rule for years beginning in 1997 or later.")],
    [clause item (mayDiffer e) (.instruction "Treat corporate item consistently.")],
    [clause (item ∧ mayDiffer e) False .inconsistencyPermitted],
    [clause item False (.condition (appearsDifferent e))],
    [clause item False (.condition (e.corporateReturnFiled && e.treatmentPossiblyDiffers))],
    [clause item False (.condition (!e.corporateReturnFiled))],
    [clause item False (.condition (disclosed e))],
    [clause item False (.condition (scheduleReliance e))],
    [clause item False (.condition (e.agencySatisfiedConsistentWithOwnerSchedule))],
    [clause item False (.condition (e.electedScheduleReliance))],
    [clause (item ∧ specialError e) False (.mathError "Assess and collect consistent adjustment under §19051.")],
    [clause active False (.condition e.itemSoClassifiedByRegulation)],
    [clause (owner ∧ e.negligenceOrDisregard) False (.instruction "Apply chapter 4 article 7 penalties starting with §19131.")],
    [clause True False (.condition (q.starts.year≥2016))]]⟩

structure FTBTime where
  year : CorporateYear
  reasonablePrescribedPart11Grant : Bool
  requestedLastDay : Date
  underpaid : Bool
  deriving Repr,ToJson,FromJson

def extension18604 (x : FTBTime) : Option Date := do
  let ordinary ← caNominalDate x.year
  if !x.reasonablePrescribedPart11Grant || !x.requestedLastDay.valid ||
     x.requestedLastDay.stamp<ordinary.stamp || x.requestedLastDay.stamp>(Procedure.months ordinary 7).stamp then none
  corpDay x.year x.requestedLastDay

def filedBy18604 (q : FTBTime) :=
  (extension18604 q).orElse fun _ => (caNominalDate q.year).bind (corpDay q.year)
def payBy18604 (q : FTBTime) := (caNominalDate q.year).bind (corpDay q.year)

inductive Custodian where
  | receiver | trusteeTitle11 | assignee | other
  deriving Repr,DecidableEq,ToJson,FromJson

inductive CorporateReports where
 | k1Federal (q : CorporateYear)
 | k1State (q : CorporateYear)
 | chapterChange (from2To3 : Bool) (taxInterestPenalty : List (Date × Nat × Nat × Nat))
 | extendCorpCA (period : FTBTime)
 | corporateBankruptcy (who : Custodian) (operatingPropertyOrBusiness : Bool) (regularFormAndTiming : Bool)
 deriving Repr,ToJson,FromJson

def returnsForEntities : CorporateReports → Plan FilingFinding
 | .k1Federal q => federalShareholder q
 | .k1State q => stateShareholder q
 | .chapterChange legal payments => sentence "18602"
     (clause legal False (.amountsOnOriginalDay payments))
 | .extendCorpCA t =>
   ⟨"18604",[
     [clause True False (.condition (extension18604 t).isSome),
      clause True False (.deadline (filedBy18604 t))],
     [clause True False (.deadline (payBy18604 t)),
      clause t.underpaid False (.instruction "Underpayment penalties without regard to the extension.")]]⟩
 | .corporateBankruptcy who operating timely =>
   let responsible := who  !=  .other && operating
   ⟨"18606",[
     [clause responsible False (.instruction "File for the corporation as it would be required to file."),
      clause responsible False (.condition timely)],
     [clause responsible False (.instruction "Collect as from the corporation in custody.")]]⟩

def companyTime (day : Nat) : FTBTime :=
  ⟨{sExample true with s1361:=false},true,⟨2026,11,day⟩,true⟩

theorem seven_month_limit :
  extension18604 (companyTime 15)=some ⟨2026,11,16⟩ ∧
  extension18604 (companyTime 16)=none ∧
  payBy18604 (companyTime 15)=some ⟨2026,4,15⟩ := by decide +kernel

theorem extra_time_to_file (q : FTBTime) (d : Date) :
   payBy18604 {q with requestedLastDay:=d}=payBy18604 q := rfl

abbrev CorporateReportsOutcome := Judgments FilingFinding
abbrev corporateK1Rule := readPlan returnsForEntities

theorem corporateK1_cases (k : String) (x : CorporateReports) (v : CorporateReportsOutcome) :
    resolve (corporateK1Rule k) x=some v ↔ permits (corporateK1Rule k) x v :=
  prescribed_effect (corporateK1Rule k) x v
end TaxLaw.HouseholdCreditsLaw
