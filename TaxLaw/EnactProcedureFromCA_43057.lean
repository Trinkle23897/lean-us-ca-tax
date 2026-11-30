import TaxLaw.StatuteResult
import TaxLaw.Collection
import TaxLaw.IndividualRules
import TaxLaw.Procedure
import TaxLaw.Refunds

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactProcedureFromCA_43057Input where
  | readCA_43057 («input» : String)
  | readCA_43453 («input» : Bool)
  | readCA_43475 («input» : Bool)
  | readCA_43604 («input» : Bool)
  | readCA_43607 («input» : TaxLaw.Date × Option TaxLaw.Date)
  | readCA_45004 («input» : Bool)
  | readCA_45008 («input» : Bool × Bool)
  | readCA_45653 («input» : Bool)
  | readCA_45705 («input» : Bool)
  | readCA_45953 («input» : Bool)
  | readCA_46004 («input» : Bool)
  | readCA_46453 («input» : Bool × Bool)
  | readCA_46504 («input» : Bool)
  | readCA_46525 («input» : Bool)
  | readCA_46703 («input» : Bool)
  | readCA_46706 («input» : TaxLaw.Date × Option TaxLaw.Date)
  | readCA_50104 («input» : Bool)
  | readCA_5302 («contextRequiresAnotherMeaning» : Bool)
  | readCA_55223 («input» : Bool)
  | readCA_55245 («input» : Bool)
  | readCA_55263 («input» : String)
  | readCA_5702 («contextRequiresAnotherMeaning» : Bool)
  | readCA_60132 («input» : Bool)
  | readCA_60152 («input» : Bool)
  | readCA_60162 («input» : Bool)
  | readCA_60365 («input» : Unit)
  | readCA_60473 («input» : Bool × Bool)
  | readCA_60708 («input» : TaxLaw.Date × Option TaxLaw.Date)
  deriving Repr, ToJson, FromJson

inductive EnactProcedureFromCA_43057Value where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | outCA_43607 (value : SourceReading.Decision (TaxLaw.Date))
  | outCA_55263 (value : SourceReading.Decision (List String))
  deriving Repr, ToJson, DecidableEq

def enactProcedureFromCA_43057Plan : EnactProcedureFromCA_43057Input → Plan EnactProcedureFromCA_43057Value
  | .readCA_43057 x =>
    ⟨"43057",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:43057@RTC43057.19961023417","6805dbbfc5db346131279a8961e33df43f1d7838d5e0af5525c8e970dd27991d"⟩ (Procedure.feeCollection "105310" "board")) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:43057@RTC43057.19961023417","6805dbbfc5db346131279a8961e33df43f1d7838d5e0af5525c8e970dd27991d"⟩,x))]⟩
  | .readCA_43453 x =>
    ⟨"43453",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:43453@RTC43453.19817563","716cc6a4579c9ca25f6459aea0fe2e2e22bddc344d5ba9e8089ff985cd84c38b"⟩ (Procedure.lostDemands )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:43453@RTC43453.19817563","716cc6a4579c9ca25f6459aea0fe2e2e22bddc344d5ba9e8089ff985cd84c38b"⟩,x))]⟩
  | .readCA_43475 x =>
    ⟨"43475",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:43475@RTC43475.19817563","f79e97efd804d4ca9375fb52d31880e723b6e62021250f08a192e01365e5d79e"⟩ (Procedure.lostDemands )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:43475@RTC43475.19817563","f79e97efd804d4ca9375fb52d31880e723b6e62021250f08a192e01365e5d79e"⟩,x))]⟩
  | .readCA_43604 x =>
    ⟨"43604",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:43604@RTC43604.19817563","7d60dd4d97fb28058fdcfeda73eb92e4ac23667294847feafa9246903998865d"⟩ (Procedure.felony )) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:43604@RTC43604.19817563","7d60dd4d97fb28058fdcfeda73eb92e4ac23667294847feafa9246903998865d"⟩,x))]⟩
  | .readCA_43607 x =>
    ⟨"43607",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:43607@RTC43607.19817563","78a8fb99fe3006e12a3dbc1149c6c84e92e1db5481127e9c85c595b04e89039d"⟩ (Procedure.prosecution false)) .outCA_43607
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:43607@RTC43607.19817563","78a8fb99fe3006e12a3dbc1149c6c84e92e1db5481127e9c85c595b04e89039d"⟩,x))]⟩
  | .readCA_45004 x =>
    ⟨"45004",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:45004@RTC45004.198713196","f5bb62d0bef66a086d97069aac2c861911edb4124ce3208829229e10a6414cb8"⟩ (Procedure.continuation )) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:45004@RTC45004.198713196","f5bb62d0bef66a086d97069aac2c861911edb4124ce3208829229e10a6414cb8"⟩,x))]⟩
  | .readCA_45008 x =>
    ⟨"45008",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:45008@RTC45008.198713196","6476b8e93730af00c33eec27925e4a36223ff435137300dea7219ef3ae91d3c5"⟩ (Procedure.territory )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:45008@RTC45008.198713196","6476b8e93730af00c33eec27925e4a36223ff435137300dea7219ef3ae91d3c5"⟩,x))]⟩
  | .readCA_45653 x =>
    ⟨"45653",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:45653@RTC45653.198713196","2cf33552dc6e066d1c787c2ea6b5e773be7420f4fd12d83044da7738581ce19c"⟩ (Procedure.lostDemands )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:45653@RTC45653.198713196","2cf33552dc6e066d1c787c2ea6b5e773be7420f4fd12d83044da7738581ce19c"⟩,x))]⟩
  | .readCA_45705 x =>
    ⟨"45705",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:45705@RTC45705.198713196","e8c073bb004f72dd6bb75fae841f86360ca01d63796593507d48aee37f05dab2"⟩ (Procedure.lostDemands )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:45705@RTC45705.198713196","e8c073bb004f72dd6bb75fae841f86360ca01d63796593507d48aee37f05dab2"⟩,x))]⟩
  | .readCA_45953 x =>
    ⟨"45953",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:45953@RTC45953.198713196","596b605decb5e778c58612c36bfcf3ab9b7cf7462dca6c65485c80d50d918b22"⟩ (Procedure.felony )) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:45953@RTC45953.198713196","596b605decb5e778c58612c36bfcf3ab9b7cf7462dca6c65485c80d50d918b22"⟩,x))]⟩
  | .readCA_46004 x =>
    ⟨"46004",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:46004@RTC46004.19913006","ef441b883839c77828638199cff868f911a1facd6e0019e0fcc2bc1b3a0f0a0e"⟩ (Procedure.continuation )) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:46004@RTC46004.19913006","ef441b883839c77828638199cff868f911a1facd6e0019e0fcc2bc1b3a0f0a0e"⟩,x))]⟩
  | .readCA_46453 x =>
    ⟨"46453",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:46453@RTC46453.19913006","b377054bfa614179865ad022123575d66a734e36e7c2059ae4cdc93c251dc0f8"⟩ (Procedure.releaseCertificate )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:46453@RTC46453.19913006","b377054bfa614179865ad022123575d66a734e36e7c2059ae4cdc93c251dc0f8"⟩,x))]⟩
  | .readCA_46504 x =>
    ⟨"46504",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:46504@RTC46504.19913006","0a1ee32316d0c48212c77fd726837e4191e537e56589f1ab4bc5cfbe35417550"⟩ (Procedure.lostDemands )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:46504@RTC46504.19913006","0a1ee32316d0c48212c77fd726837e4191e537e56589f1ab4bc5cfbe35417550"⟩,x))]⟩
  | .readCA_46525 x =>
    ⟨"46525",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:46525@RTC46525.19913006","00b05a2e2eabf8c1d4105a1fd6c96d81ad2e96a31985a800cbd3bfb0d7bf3b59"⟩ (Procedure.lostDemands )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:46525@RTC46525.19913006","00b05a2e2eabf8c1d4105a1fd6c96d81ad2e96a31985a800cbd3bfb0d7bf3b59"⟩,x))]⟩
  | .readCA_46703 x =>
    ⟨"46703",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:46703@RTC46703.19913006","f83c9d49c761ce8f17e60aa551d328140421f4b2e8905130869ffc4cb8face66"⟩ (Procedure.felony )) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:46703@RTC46703.19913006","f83c9d49c761ce8f17e60aa551d328140421f4b2e8905130869ffc4cb8face66"⟩,x))]⟩
  | .readCA_46706 x =>
    ⟨"46706",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:46706@RTC46706.19913006","3a96b5d4619783ac45bd573063f48b08aef2b0f77e27ecc64a50a5947ae95cec"⟩ (Procedure.prosecution false)) .outCA_43607
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:46706@RTC46706.19913006","3a96b5d4619783ac45bd573063f48b08aef2b0f77e27ecc64a50a5947ae95cec"⟩,x))]⟩
  | .readCA_50104 x =>
    ⟨"50104",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:50104@RTC50104.198914426","2b99108619fb385966d650d6d7f07c36795219e2d02b28dd54b2c05653a1c02a"⟩ (Procedure.continuation )) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:50104@RTC50104.198914426","2b99108619fb385966d650d6d7f07c36795219e2d02b28dd54b2c05653a1c02a"⟩,x))]⟩
  | .readCA_5302 x =>
    ⟨"5302",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:5302@RTC5302.19611703","e6ccb98c36a6a82bbfecf0e58bd2578cafdb6821b7d177e008dfb97243137367"⟩ (Procedure.definitions )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:5302@RTC5302.19611703","e6ccb98c36a6a82bbfecf0e58bd2578cafdb6821b7d177e008dfb97243137367"⟩,x))]⟩
  | .readCA_55223 x =>
    ⟨"55223",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:55223@RTC55223.19924071","72f0a6b706ed59d08182c469b16f778b6be576d6161c35d4260d6cbef67bbb0e"⟩ (Procedure.lostDemands )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:55223@RTC55223.19924071","72f0a6b706ed59d08182c469b16f778b6be576d6161c35d4260d6cbef67bbb0e"⟩,x))]⟩
  | .readCA_55245 x =>
    ⟨"55245",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:55245@RTC55245.19924071","20a91d3bfbc70d83261f7d81bd071aca9e9c480ae9eafa94823e118a558f09e3"⟩ (Procedure.lostDemands )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:55245@RTC55245.19924071","20a91d3bfbc70d83261f7d81bd071aca9e9c480ae9eafa94823e118a558f09e3"⟩,x))]⟩
  | .readCA_55263 x =>
    ⟨"55263",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:55263@RTC55263.199860954","50394b8882059d68c9c048a60040c15c00ec920aceebb236892aea9fe95d1a18"⟩ (Procedure.litigate "55263(a)")) .outCA_55263
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:55263@RTC55263.199860954","50394b8882059d68c9c048a60040c15c00ec920aceebb236892aea9fe95d1a18"⟩,x))]⟩
  | .readCA_5702 x =>
    ⟨"5702",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:5702@RTC5702.19711759","05e02099987f94bbb6f7b95f2f09195097c8124551544b0531a4b936f940ef0b"⟩ (Procedure.definitions )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:5702@RTC5702.19711759","05e02099987f94bbb6f7b95f2f09195097c8124551544b0531a4b936f940ef0b"⟩,x))]⟩
  | .readCA_60132 x =>
    ⟨"60132",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:60132@RTC60132.199491217","24139bbaff6e93c49e5a3c5eecbddef67f4382c6f3d5193edc8801b7a959760f"⟩ (Procedure.applicationForm )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:60132@RTC60132.199491217","24139bbaff6e93c49e5a3c5eecbddef67f4382c6f3d5193edc8801b7a959760f"⟩,x))]⟩
  | .readCA_60152 x =>
    ⟨"60152",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:60152@RTC60152.199491217","f86e2dcce8cb81f2006533f8f20836b5f1b0e0101c8223e36f333255a7cebae5"⟩ (Procedure.applicationForm )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:60152@RTC60152.199491217","f86e2dcce8cb81f2006533f8f20836b5f1b0e0101c8223e36f333255a7cebae5"⟩,x))]⟩
  | .readCA_60162 x =>
    ⟨"60162",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:60162@RTC60162.199491217","fab6e45c51ab4565862e5e6dcbc01c2bd1c53b90275c402f678af306312a7998"⟩ (Procedure.applicationForm )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:60162@RTC60162.199491217","fab6e45c51ab4565862e5e6dcbc01c2bd1c53b90275c402f678af306312a7998"⟩,x))]⟩
  | .readCA_60365 x =>
    ⟨"60365",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:60365@RTC60365.199491217","af7d9460e38c00d0e4ef9a60c6ae6f762bd66bab514ac642341a9d16bdd27cb9"⟩ (Procedure.cumulative )) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:60365@RTC60365.199491217","af7d9460e38c00d0e4ef9a60c6ae6f762bd66bab514ac642341a9d16bdd27cb9"⟩,x))]⟩
  | .readCA_60473 x =>
    ⟨"60473",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:60473@RTC60473.199491217","327b9023a7f2406c0090ef225c55c4c123341908c98241232629a1799bf8db6f"⟩ (Procedure.releaseCertificate )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:60473@RTC60473.199491217","327b9023a7f2406c0090ef225c55c4c123341908c98241232629a1799bf8db6f"⟩,x))]⟩
  | .readCA_60708 x =>
    ⟨"60708",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:60708@RTC60708.199491217","8c752e876b79066daf8a2a6eaa13c843843a3140272e3952d64d07d77f9663ea"⟩ (Procedure.prosecution true)) .outCA_43607
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:60708@RTC60708.199491217","8c752e876b79066daf8a2a6eaa13c843843a3140272e3952d64d07d77f9663ea"⟩,x))]⟩

def enactProcedureFromCA_43057Rule := readPlan enactProcedureFromCA_43057Plan
theorem enactProcedureFromCA_43057_cases (k : String) (x : EnactProcedureFromCA_43057Input) (v : Judgments EnactProcedureFromCA_43057Value) :
    resolve (enactProcedureFromCA_43057Rule k) x = some v ↔ permits (enactProcedureFromCA_43057Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
