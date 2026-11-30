import TaxLaw.StatuteFormats
import TaxLaw.Collection
import TaxLaw.IndividualRules
import TaxLaw.Procedure
import TaxLaw.Refunds
import TaxLaw.SalesRefund

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactProcedureFromCA_61001Input where
  | readCA_61001 («input» : Bool)
  | readCA_7302 («contextRequiresAnotherMeaning» : Bool)
  | readCA_7731 («input» : Unit)
  | readCA_8406 («input» : TaxLaw.Date × Option TaxLaw.Date)
  | readCA_8602 («contextRequiresAnotherMeaning» : Bool)
  | readCA_8609 («input» : Bool × Bool)
  | readCA_9023 («input» : Bool × Bool)
  | readCA_9173_6 («input» : Bool)
  | readCA_9355 («input» : TaxLaw.Date × Option TaxLaw.Date)
  | readCA_17002 («contextRequiresAnotherMeaning» : Bool)
  | readCA_17028 («input» : Bool)
  | readCA_23030 («contextRequiresAnotherMeaning» : Bool)
  | readCA_23052 («input» : Bool)
  | readCA_30401 («input» : Bool × Bool)
  | readCA_38614 («input» : TaxLaw.Procedure.Recourse)
  | readCA_38617 («input» : Bool × Bool)
  | readCA_40128 («input» : TaxLaw.Procedure.Recourse)
  | readCA_40131 («input» : Bool × Bool)
  | readCA_6002 («contextRequiresAnotherMeaning» : Bool)
  | readCA_6017 («input» : Bool × Bool)
  | readCA_6487_1 («input» : Bool × Bool × Bool × TaxLaw.Date)
  | readCA_6514_1 («input» : Nat × Bool)
  | readCA_6832_5 («input» : TaxLaw.Procedure.AnnualStatement)
  | readCA_6902_3 («input» : TaxLaw.Procedure.Enforcement)
  | readCA_6905 («input» : Bool)
  | readCA_6931 («input» : Bool × Bool)
  | readCA_6932 («input» : Bool)
  | readCA_6934 («input» : TaxLaw.Procedure.Recourse)
  deriving Repr, ToJson, FromJson

inductive EnactProcedureFromCA_61001Value where
  | outCA_61001 (value : SourceReading.Decision (Option String))
  | test (value : SourceReading.Decision (Bool))
  | instruction (value : SourceReading.Decision (String))
  | outCA_8406 (value : SourceReading.Decision (TaxLaw.Date))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_6832_5 (value : SourceReading.Decision (Nat × Nat × Nat × Nat))
  deriving Repr, ToJson, DecidableEq

def enactProcedureFromCA_61001Plan : EnactProcedureFromCA_61001Input → Plan EnactProcedureFromCA_61001Value
  | .readCA_61001 x =>
    ⟨"61001",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:61001@RTC61001.2020387","d7d2ff240006520c6cb16e341771807bc3bfb5e62792f5fc24eeb36ac96a7bf2"⟩ (Procedure.employee )) .outCA_61001
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:61001@RTC61001.2020387","d7d2ff240006520c6cb16e341771807bc3bfb5e62792f5fc24eeb36ac96a7bf2"⟩,x))]⟩
  | .readCA_7302 x =>
    ⟨"7302",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:7302@RTC7302.200010532","ddb4b72d25e5836903cf438c20fe43c0efb81124bf95bad4c42b7e2b924a8f8e"⟩ (Procedure.definitions )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:7302@RTC7302.200010532","ddb4b72d25e5836903cf438c20fe43c0efb81124bf95bad4c42b7e2b924a8f8e"⟩,x))]⟩
  | .readCA_7731 x =>
    ⟨"7731",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:7731@RTC7731.2000105312","477271b7d7468e22afdc0e7dee1109a18246bd08adfc614118c7981ec7662a61"⟩ (Procedure.cumulative )) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:7731@RTC7731.2000105312","477271b7d7468e22afdc0e7dee1109a18246bd08adfc614118c7981ec7662a61"⟩,x))]⟩
  | .readCA_8406 x =>
    ⟨"8406",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:8406@RTC8406.2000105348","b34560010f423c26b87f6f5827ade35ed5f0c014b20a1838154ba95cc33def4a"⟩ (Procedure.prosecution true)) .outCA_8406
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:8406@RTC8406.2000105348","b34560010f423c26b87f6f5827ade35ed5f0c014b20a1838154ba95cc33def4a"⟩,x))]⟩
  | .readCA_8602 x =>
    ⟨"8602",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:8602@RTC8602.194138","4f56a59063b703a2d42891c8796b446110402f98a5f931a9fc830344a70ed13d"⟩ (Procedure.definitions )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:8602@RTC8602.194138","4f56a59063b703a2d42891c8796b446110402f98a5f931a9fc830344a70ed13d"⟩,x))]⟩
  | .readCA_8609 x =>
    ⟨"8609",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:8609@RTC8609.194138","a95304b95c602e01dc82d4f85c1aec74702023bf89ba5132a1163f71cffddf1e"⟩ (Procedure.territory )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:8609@RTC8609.194138","a95304b95c602e01dc82d4f85c1aec74702023bf89ba5132a1163f71cffddf1e"⟩,x))]⟩
  | .readCA_9023 x =>
    ⟨"9023",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:9023@RTC9023.1986136121","c2159094144adb69a3d1c768635c2c79f1d403a190537fb4cabe457479e6ca5f"⟩ (Procedure.releaseCertificate )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:9023@RTC9023.1986136121","c2159094144adb69a3d1c768635c2c79f1d403a190537fb4cabe457479e6ca5f"⟩,x))]⟩
  | .readCA_9173_6 x =>
    ⟨"9173.6",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:9173.6@RTC9173.6.19572129","c3ade16f44420b3252cfa5d392c39f70b7c02fed0754e9b9073f2ef46c42b055"⟩ (Procedure.lostDemands )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:9173.6@RTC9173.6.19572129","c3ade16f44420b3252cfa5d392c39f70b7c02fed0754e9b9073f2ef46c42b055"⟩,x))]⟩
  | .readCA_9355 x =>
    ⟨"9355",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:9355@RTC9355.1986136122","7c46be8fb57d838e712da0925a3338122ec98a9fe29c4b68e544a30b87e698b8"⟩ (Procedure.prosecution true)) .outCA_8406
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:9355@RTC9355.1986136122","7c46be8fb57d838e712da0925a3338122ec98a9fe29c4b68e544a30b87e698b8"⟩,x))]⟩
  | .readCA_17002 x =>
    ⟨"17002",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:17002@RTC17002.1955939","1b48df466d172681e2428db9df0783a2cd22ab4c85e5563c6a977677b98d891e"⟩ (Procedure.definitions )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:17002@RTC17002.1955939","1b48df466d172681e2428db9df0783a2cd22ab4c85e5563c6a977677b98d891e"⟩,x))]⟩
  | .readCA_17028 x =>
    ⟨"17028",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:17028@RTC17028.1955939","e274a7d6a52ab00e83a89252fd18f1479107e91835161f7ba3b1f2bdd0357e5f"⟩ (Procedure.continuation )) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:17028@RTC17028.1955939","e274a7d6a52ab00e83a89252fd18f1479107e91835161f7ba3b1f2bdd0357e5f"⟩,x))]⟩
  | .readCA_23030 x =>
    ⟨"23030",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:23030@RTC23030.1949557","053ad89ddb13ffaf10ad03ea6f20f2d2c74fb13affacefa3c36a1a90db0bec37"⟩ (Procedure.definitions )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:23030@RTC23030.1949557","053ad89ddb13ffaf10ad03ea6f20f2d2c74fb13affacefa3c36a1a90db0bec37"⟩,x))]⟩
  | .readCA_23052 x =>
    ⟨"23052",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:23052@RTC23052.1955938","4053e7ecfa429605d2408e1e094138a8c5a08a9136fbeebc8dea26d3b45fae6d"⟩ (Procedure.continuation )) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:23052@RTC23052.1955938","4053e7ecfa429605d2408e1e094138a8c5a08a9136fbeebc8dea26d3b45fae6d"⟩,x))]⟩
  | .readCA_30401 x =>
    ⟨"30401",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:30401@RTC30401.19591040","c1985b283f05b68ab7236615ca033cda4eb2c65a5b404b8ee08f56848c16d395"⟩ (Procedure.injunction )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:30401@RTC30401.19591040","c1985b283f05b68ab7236615ca033cda4eb2c65a5b404b8ee08f56848c16d395"⟩,x))]⟩
  | .readCA_38614 x =>
    ⟨"38614",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:38614@RTC38614.1976176","6872232790c065eaf6408d98ec9c589fddaabdcc141a1f2c2138b4172e0a438f"⟩ (Procedure.deemedDenied )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:38614@RTC38614.1976176","6872232790c065eaf6408d98ec9c589fddaabdcc141a1f2c2138b4172e0a438f"⟩,x))]⟩
  | .readCA_38617 x =>
    ⟨"38617",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:38617@RTC38617.1976176","8c38345585c0397122e6126abb7760d44ff9c7a93c17e76dd0d0385bc36c26e0"⟩ (Procedure.noAssigneeJudgment )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:38617@RTC38617.1976176","8c38345585c0397122e6126abb7760d44ff9c7a93c17e76dd0d0385bc36c26e0"⟩,x))]⟩
  | .readCA_40128 x =>
    ⟨"40128",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:40128@RTC40128.1974991","742650506ab6d8b8dc0f4d7cc393be51bfd9a13b0bf8713761ceec74a883b14a"⟩ (Procedure.deemedDenied )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:40128@RTC40128.1974991","742650506ab6d8b8dc0f4d7cc393be51bfd9a13b0bf8713761ceec74a883b14a"⟩,x))]⟩
  | .readCA_40131 x =>
    ⟨"40131",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:40131@RTC40131.1974991","3818d3276189ca6a6085dc3c8a216e50c614142491829adbb95f4eb1ba0448a9"⟩ (Procedure.noAssigneeJudgment )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:40131@RTC40131.1974991","3818d3276189ca6a6085dc3c8a216e50c614142491829adbb95f4eb1ba0448a9"⟩,x))]⟩
  | .readCA_6002 x =>
    ⟨"6002",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:6002@RTC6002.194136","cf7f233f0accabd50f43de1525565657198dd2a7ebdcc30f9f8e85630bda7236"⟩ (Procedure.definitions )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:6002@RTC6002.194136","cf7f233f0accabd50f43de1525565657198dd2a7ebdcc30f9f8e85630bda7236"⟩,x))]⟩
  | .readCA_6017 x =>
    ⟨"6017",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:6017@RTC6017.194136","6acc50172060da75e148db8ec76060c7614bbdb8c146c767fd345c09db7a367c"⟩ (Procedure.territory )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:6017@RTC6017.194136","6acc50172060da75e148db8ec76060c7614bbdb8c146c767fd345c09db7a367c"⟩,x))]⟩
  | .readCA_6487_1 x =>
    ⟨"6487.1",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:6487.1@RTC6487.1.20244996","5f8c5898af8f0238e0563bbf3fffab7a897f20a7dc5824c51f20e8aedd449624"⟩ (Procedure.deathNotice )) .outCA_8406
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:6487.1@RTC6487.1.20244996","5f8c5898af8f0238e0563bbf3fffab7a897f20a7dc5824c51f20e8aedd449624"⟩,x))]⟩
  | .readCA_6514_1 x =>
    ⟨"6514.1",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:6514.1@RTC6514.1.198414907","087f8613800267deb87e21063ee0588cc06f4cc4c4ae44a9b7cd969ea35a7d72"⟩ (Procedure.vehicleEvasion )) .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:6514.1@RTC6514.1.198414907","087f8613800267deb87e21063ee0588cc06f4cc4c4ae44a9b7cd969ea35a7d72"⟩,x))]⟩
  | .readCA_6832_5 x =>
    ⟨"6832.5",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:6832.5@RTC6832.5.19999291.5","a3eadc545d41030cf52a05650f62284eda678bea10c74402f658d8c56130727e"⟩ (Procedure.statement "6832" 20000701)) .outCA_6832_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:6832.5@RTC6832.5.19999291.5","a3eadc545d41030cf52a05650f62284eda678bea10c74402f658d8c56130727e"⟩,x))]⟩
  | .readCA_6902_3 x =>
    ⟨"6902.3",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:6902.3@RTC6902.3.2006538617","fd9253250bc71bdd20219c340214f728585e2548269c178a8694e7330f91b4be"⟩ (Procedure.enforcementRefund "6902")) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:6902.3@RTC6902.3.2006538617","fd9253250bc71bdd20219c340214f728585e2548269c178a8694e7330f91b4be"⟩,x))]⟩
  | .readCA_6905 x =>
    ⟨"6905",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:6905@RTC6905.194136","049095b4bb8f87dc6d627c124c13560d974b83e491b8dfd06250839cba611fb7"⟩ (Procedure.lostDemands )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:6905@RTC6905.194136","049095b4bb8f87dc6d627c124c13560d974b83e491b8dfd06250839cba611fb7"⟩,x))]⟩
  | .readCA_6931 x =>
    ⟨"6931",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:6931@RTC6931.194136","3188fc14ca42aa81f1ce471e8475ca2896b521958ff44cc5cb1c2775bb3fd539"⟩ (Procedure.injunction )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:6931@RTC6931.194136","3188fc14ca42aa81f1ce471e8475ca2896b521958ff44cc5cb1c2775bb3fd539"⟩,x))]⟩
  | .readCA_6932 x =>
    ⟨"6932",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:6932@RTC6932.1984144191","a47a21a0def7efc582fb558817b48d3b429689d761472181e28547ad954dd4c9"⟩ (Procedure.noClaimNoAction )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:6932@RTC6932.1984144191","a47a21a0def7efc582fb558817b48d3b429689d761472181e28547ad954dd4c9"⟩,x))]⟩
  | .readCA_6934 x =>
    ⟨"6934",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:6934@RTC6934.194136","8ddb0742780053ba912cde48f4bc3f11df130269c8389891438f03de843a0916"⟩ (Procedure.deemedDenied )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:6934@RTC6934.194136","8ddb0742780053ba912cde48f4bc3f11df130269c8389891438f03de843a0916"⟩,x))]⟩

def enactProcedureFromCA_61001Rule := readPlan enactProcedureFromCA_61001Plan
theorem enactProcedureFromCA_61001_cases (k : String) (x : EnactProcedureFromCA_61001Input) (v : Judgments EnactProcedureFromCA_61001Value) :
    resolve (enactProcedureFromCA_61001Rule k) x = some v ↔ permits (enactProcedureFromCA_61001Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
