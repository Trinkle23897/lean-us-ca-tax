import TaxLaw.StatuteFormats
import TaxLaw.Procedure
import TaxLaw.Refunds

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactProcedureFromCA_6935Input where
  | readCA_6935 («input» : TaxLaw.Procedure.Judgment)
  | readCA_6936 («input» : TaxLaw.Procedure.JudgmentInterest)
  | readCA_6937 («input» : Bool × Bool)
  | readCA_7058 («input» : Bool × Bool)
  | readCA_7082 («input» : Bool)
  | readCA_7095 («input» : Nat × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactProcedureFromCA_6935Value where
  | outCA_6935 (value : SourceReading.Decision (Nat × Nat))
  | outCA_6936 (value : SourceReading.Decision (Nat × Nat × Nat × String))
  | test (value : SourceReading.Decision (Bool))
  | outCA_7058 (value : SourceReading.Decision (Bool × Bool))
  deriving Repr, ToJson, DecidableEq

def enactProcedureFromCA_6935Plan : EnactProcedureFromCA_6935Input → Plan EnactProcedureFromCA_6935Value
  | .readCA_6935 x =>
    ⟨"6935",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:6935@RTC6935.1945926","1f8bdc35eeec5b58356cb6effeca1c9660280b6e438fcf602fb2ccd74bb70cbb"⟩ (Procedure.award true)) .outCA_6935
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:6935@RTC6935.1945926","1f8bdc35eeec5b58356cb6effeca1c9660280b6e438fcf602fb2ccd74bb70cbb"⟩,x))]⟩
  | .readCA_6936 x =>
    ⟨"6936",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:6936@RTC6936.19912367.6","cf07a1ce64f69b9e02aefe8118934979dc4a4709b70a413c9b3898e8695665c7"⟩ (Procedure.judgmentInterest )) .outCA_6936
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:6936@RTC6936.19912367.6","cf07a1ce64f69b9e02aefe8118934979dc4a4709b70a413c9b3898e8695665c7"⟩,x))]⟩
  | .readCA_6937 x =>
    ⟨"6937",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:6937@RTC6937.194136","069c43e533d19e26682d21e67af978a9e6f0d5e938d4fd4b87ed89aa2fa67943"⟩ (Procedure.noAssigneeJudgment )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:6937@RTC6937.194136","069c43e533d19e26682d21e67af978a9e6f0d5e938d4fd4b87ed89aa2fa67943"⟩,x))]⟩
  | .readCA_7058 x =>
    ⟨"7058",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:7058@RTC7058.1974610","3ea6beae6bbb542d8c198c4b55af1628ff46ba851dce188084c092bc9c717dc8"⟩ (Procedure.serviceProof )) .outCA_7058
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:7058@RTC7058.1974610","3ea6beae6bbb542d8c198c4b55af1628ff46ba851dce188084c092bc9c717dc8"⟩,x))]⟩
  | .readCA_7082 x =>
    ⟨"7082",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:7082@RTC7082.198815741","31edbe310bd6a7204feff80a2046df2e1981da7eda8518510f0afcd317a0e8ad"⟩ (Procedure.administer )) .outCA_7058
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:7082@RTC7082.198815741","31edbe310bd6a7204feff80a2046df2e1981da7eda8518510f0afcd317a0e8ad"⟩,x))]⟩
  | .readCA_7095 x =>
    ⟨"7095",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:7095@RTC7095.198815741","d35aff2f123475d0e3617d3df340fc6e3cf41528a3af478b7c3e232e43d47822"⟩ (Procedure.levyAdjustment )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:7095@RTC7095.198815741","d35aff2f123475d0e3617d3df340fc6e3cf41528a3af478b7c3e232e43d47822"⟩,x))]⟩

def enactProcedureFromCA_6935Rule := readPlan enactProcedureFromCA_6935Plan
theorem enactProcedureFromCA_6935_cases (k : String) (x : EnactProcedureFromCA_6935Input) (v : Judgments EnactProcedureFromCA_6935Value) :
    resolve (enactProcedureFromCA_6935Rule k) x = some v ↔ permits (enactProcedureFromCA_6935Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
