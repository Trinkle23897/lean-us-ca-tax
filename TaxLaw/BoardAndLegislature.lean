import TaxLaw.ParagraphJudgments
import TaxLaw.BoardOpinions
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Construction (Matter)

structure Competence where
  asOf : Date
  transferredAppeal15670 : Bool
  retainedUnder15600bc : Bool
  changedContextB : Bool
  changedContextC : Bool
  deriving Repr, ToJson, FromJson

def toAppeals (c : Competence) := c.transferredAppeal15670 && !c.changedContextB
def toBoard (c : Competence) := c.retainedUnder15600bc && !c.changedContextC

inductive NewBenefit where
 | grossIncomeExclusion | credit | deduction | otherExclusion | exemption | otherTaxBenefit
 | none
 deriving Repr, ToJson, FromJson, DecidableEq

structure Introduced where
  date : Date
  newPart10Or11 : Bool
  benefit : NewBenefit
  part1Exemption : Bool
  legislativeDeterminationNoData : Bool
  taxpayerDataCollected : Bool
  deriving Repr, ToJson, FromJson

def mustSpecify (b : Introduced) :=
  b.date.valid && b.date.stamp≥20200101 &&
   ((b.newPart10Or11 && b.benefit  !=  .none) || b.part1Exemption)

def dataExcuse (b : Introduced) :=
  b.newPart10Or11 && b.benefit == .grossIncomeExclusion && b.legislativeDeterminationNoData

inductive PublicBody where
 | agencyRole (c : Competence)
 | transferredJob (directorOrOfficer : Bool) (transferred15570_22 contextOtherwise : Bool)
 | boardPrecedent (matter : Matter) (opinionMemberDisagrees concursForDifferentReason : Bool)
 | newExpenditure (proposal : Introduced)
 deriving Repr, ToJson, FromJson

inductive Guidance where
 | cdtfa | ota | stateBoard | directorOfCDTFA | incompatibleTransfersNeedReview
 | operativeFrom (d : Date) | publishWrittenDispositionOnline (deadline : Date)
 | removeConsentActions | includeAllSix | findings | issues | law | analysis | disposition | members
 | maySubmitReasonedDissent | maySubmitReasonedConcurrence | separateOpinionPublishedSameWay
 | mayCiteToBoard | summaryCannotBePrecedent
 | requireEvaluationContents | goalsPurposesObjectives | performanceIndicators
 | annualChangeDataBaselinesAndResponsibleEntities | indicatorsAndDataExcused
 | countedAsTaxExpenditure | protectUnder7056_5and19542
 deriving Repr, ToJson, DecidableEq

def authoritySchedule : PublicBody → Plan Guidance
 | .agencyRole c =>
    let active := c.asOf.valid ∧ 20170701 ≤ c.asOf.stamp
    let appeal := toAppeals c
    let boe := toBoard c
    ⟨"20",[[clause active (appeal ∨ boe) .cdtfa,
             clause (active ∧ appeal ∧ boe) False .incompatibleTransfersNeedReview],
            [clause (active ∧ c.transferredAppeal15670) (c.changedContextB ∨ boe) .ota],
            [clause (active ∧ c.retainedUnder15600bc) (c.changedContextC ∨ appeal) .stateBoard],
            [clause True False (.operativeFrom ⟨2017,7,1⟩)]]⟩
 | .transferredJob director transferred other => ⟨"20.5",[
     [clause (transferred ∧ ¬director) other .cdtfa],
     [clause (transferred ∧ director) other .directorOfCDTFA]]⟩
 | .boardPrecedent m disagrees concurs =>
    let authority := m.decision.valid ∧ m.section40ControlsNoOverride ∧
       Construction.boardFor m = .equalization
    let publish := authority ∧ m.disputedDollars≥500000
    let opinion := authority ∧ m.disposition ≠ .summary
    let field := fun v : Guidance => [clause publish m.consentCalendar v]
    ⟨"40",[field (.publishWrittenDispositionOnline (Examination.add 120 m.decision)),
      [clause (authority ∧ m.consentCalendar) False .removeConsentActions],
      field .includeAllSix,field .findings,field .issues,field .law,
      field .analysis,field .disposition,field .members,
      [clause (opinion ∧ disagrees) False .maySubmitReasonedDissent],
      [clause (opinion ∧ concurs) False .maySubmitReasonedConcurrence],
      [clause (opinion ∧ publish ∧ m.separateOpinionValidlySubmitted)
          m.consentCalendar .separateOpinionPublishedSameWay],
      [clause (opinion ∧ m.adopted) m.depublishedOverruledOrSuperseded .mayCiteToBoard,
       clause (authority ∧ m.disposition = .summary) False .summaryCannotBePrecedent]]⟩
 | .newExpenditure b =>
    let obligation := mustSpecify b
    let except := dataExcuse b
    ⟨"41",[[clause obligation False .requireEvaluationContents],
           [clause obligation False .goalsPurposesObjectives],
           [clause obligation except .performanceIndicators],
           [clause obligation except .annualChangeDataBaselinesAndResponsibleEntities],
           [clause (obligation ∧ except) False .indicatorsAndDataExcused],
           [clause (b.benefit≠.none ∨ b.part1Exemption) False .countedAsTaxExpenditure],
           [clause b.taxpayerDataCollected False .protectUnder7056_5and19542]]⟩

theorem no_simultaneous_boards (c : Competence) :
    let a := decidePlan (authoritySchedule (.agencyRole c))
    ¬(claimAt a 1 0 = some (.enacted .ota) ∧
      claimAt a 2 0 = some (.enacted .stateBoard)) := by
  dsimp only
  rw [every_effect_iff,every_effect_iff]
  simp [claimAt,authoritySchedule,clause,toBoard,toAppeals]
  grind

theorem goals_even_without_data (b : Introduced) (h : mustSpecify b) :
   claimAt (decidePlan (authoritySchedule (.newExpenditure b))) 1 0 =
       some (.enacted .goalsPurposesObjectives) := by
  rw [every_effect_iff]
  simp [authoritySchedule,claimAt,clause,h]

theorem published_is_not_enough (m : Matter) (a b : Bool) (x : m.disposition = .summary) :
    claimAt (decidePlan (authoritySchedule (.boardPrecedent m a b))) 12 0 ≠
      some (.enacted .mayCiteToBoard) := by
   intro h
   rw [every_effect_iff] at h
   simp [claimAt,authoritySchedule,clause,x] at h

def grossBill (finding : Bool) : PublicBody :=
  .newExpenditure ⟨⟨2025,1,6⟩,true,.grossIncomeExclusion,false,finding,true⟩
def precedentCase (summary : Bool) : PublicBody :=
  .boardPrecedent (Construction.exampleOpinion 500000 (if summary then .summary else .formal) false) true false

abbrev PublicBodyOutcome := Judgments Guidance
abbrev boardPlanRule := readPlan authoritySchedule

theorem boardPlan_cases (k : String) (x : PublicBody) (v : PublicBodyOutcome) :
    resolve (boardPlanRule k) x=some v ↔ permits (boardPlanRule k) x v :=
  prescribed_effect (boardPlanRule k) x v
end TaxLaw.CodeConstructionLaw
