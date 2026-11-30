import TaxLaw.SingleArticleOutcomes
import TaxLaw.ChangeConsent
import TaxLaw.OpenAndClosedDefinitions
import TaxLaw.PartBasis
import TaxLaw.PartContinuity
import TaxLaw.PartMeaning
import TaxLaw.PartYear
import TaxLaw.PublicGrants
import TaxLaw.StudentDebt
import TaxLaw.TiesToEarlierLaw

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificOtherStateTest where
  | byCA_24632 («facts» : TaxLaw.AccountingYear.ShortFacts)
  | byCA_24633 («facts» : TaxLaw.AccountingYear.Proposal)
  | byCA_17131_13 («facts» : TaxLaw.Aid.Grant)
  | byCA_17131_14 («facts» : TaxLaw.Aid.Grant)
  | byCA_17131_18 («facts» : TaxLaw.Aid.Grant)
  | byCA_17131_9 («facts» : TaxLaw.Aid.Grant)
  | byCA_17132_1 («facts» : TaxLaw.Aid.Grant)
  | byCA_17132_7 («facts» : TaxLaw.Aid.Grant)
  | byCA_17141_1 («facts» : TaxLaw.Aid.Grant)
  | byCA_17153_5 («facts» : TaxLaw.Aid.Grant)
  | byCA_17155_5 («facts» : TaxLaw.Aid.Grant)
  | byCA_17156_5 («facts» : TaxLaw.Aid.Grant)
  | byCA_17157 («facts» : TaxLaw.Aid.Grant)
  | byCA_24315 («facts» : TaxLaw.Aid.Grant)
  | byCA_17134 («facts» : TaxLaw.Cancellation.Student)
  | byCA_17005 («facts» : TaxLaw.Conform.Person)
  | byCA_17007 («facts» : TaxLaw.Conform.Person)
  | byCA_17009 («facts» : TaxLaw.Conform.SpecialEntity)
  | byCA_17011 («facts» : TaxLaw.Conform.Closing)
  | byCA_17017 («facts» : TaxLaw.Conform.Place)
  | byCA_17018 («facts» : TaxLaw.Conform.Place)
  | byCA_17019 («facts» : TaxLaw.Conform.Place)
  | byCA_17020_5 («forGain» : Bool × Nat × Nat)
  | byCA_17026 («facts» : TaxLaw.Date)
  | byCA_17030 («facts» : TaxLaw.Conform.PriorLaw)
  deriving Repr, ToJson, FromJson

inductive SpecificOtherStateResult where
  | test (value : SourceReading.Decision (Bool))
  | resultCA_17131_13 (value : SourceReading.Decision (TaxLaw.Aid.Treatment))
  | resultCA_17134 (value : SourceReading.Decision (Bool × Bool))
  | instruction (value : SourceReading.Decision (String))
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def specificOtherStatePlan : SpecificOtherStateTest → Plan SpecificOtherStateResult
  | .byCA_24632 x =>
    ⟨"24632",[singleArticle AccountingYear.companyMatch.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24633 x =>
    ⟨"24633",[singleArticle AccountingYear.permissionCorpCA.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17131_13 x =>
    ⟨"17131.13",[singleArticle Aid.benefit8257.rule .resultCA_17131_13
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17131_14 x =>
    ⟨"17131.14",[singleArticle Aid.victim.rule .resultCA_17131_13
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17131_18 x =>
    ⟨"17131.18",[singleArticle Aid.program15990.rule .resultCA_17131_13
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17131_9 x =>
    ⟨"17131.9",[singleArticle Aid.supplement.rule .resultCA_17131_13
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17132_1 x =>
    ⟨"17132.1",[singleArticle Aid.agentPayment.rule .resultCA_17131_13
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17132_7 x =>
    ⟨"17132.7",[singleArticle Aid.ray.rule .resultCA_17131_13
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17141_1 x =>
    ⟨"17141.1",[singleArticle Aid.subsidy.rule .resultCA_17131_13
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17153_5 x =>
    ⟨"17153.5",[singleArticle Aid.recycling.rule .resultCA_17131_13
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17155_5 x =>
    ⟨"17155.5",[singleArticle Aid.warLabor.rule .resultCA_17131_13
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17156_5 x =>
    ⟨"17156.5",[singleArticle Aid.reparation.rule .resultCA_17131_13
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17157 x =>
    ⟨"17157",[singleArticle Aid.wrongfulState.rule .resultCA_17131_13
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_24315 x =>
    ⟨"24315",[singleArticle Aid.companyRecycling.rule .resultCA_17131_13
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17134 x =>
    ⟨"17134",[singleArticle Cancellation.campusProgram.rule .resultCA_17134
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17005 x =>
    ⟨"17005",[singleArticle Conform.individual.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17007 x =>
    ⟨"17007",[singleArticle Conform.person.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17009 x =>
    ⟨"17009",[singleArticle Conform.pitCorporation.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17011 x =>
    ⟨"17011",[singleArticle Conform.regularFY.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17017 x =>
    ⟨"17017",[singleArticle Conform.unitedStates.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17018 x =>
    ⟨"17018",[singleArticle Conform.caState.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17019 x =>
    ⟨"17019",[singleArticle Conform.foreignPlace.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17020_5 x =>
    ⟨"17020.5",[singleArticle Conform.valueFloor.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17026 x =>
    ⟨"17026",[singleArticle Conform.firstIncome.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17030 x =>
    ⟨"17030",[singleArticle Conform.convert1954.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificOtherStateRule := readPlan specificOtherStatePlan
theorem specificOtherState_cases (k : String) (x : SpecificOtherStateTest) (v : Judgments SpecificOtherStateResult) :
    resolve (specificOtherStateRule k) x = some v ↔ permits (specificOtherStateRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
