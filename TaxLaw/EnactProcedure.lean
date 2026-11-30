import TaxLaw.StatuteFormats
import TaxLaw.Collection
import TaxLaw.IndividualRules
import TaxLaw.ManagedAudit
import TaxLaw.Procedure
import TaxLaw.Refunds

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactProcedureInput where
  | readCA_11202 («contextRequiresAnotherMeaning» : Bool)
  | readCA_11205 («input» : Bool × Bool)
  | readCA_11523 («input» : Bool × Bool)
  | readCA_11574_5 («input» : Bool)
  | readCA_13616 («input» : Nat)
  | readCA_16701 («contextRequiresAnotherMeaning» : Bool)
  | readCA_2927_6 («input» : TaxLaw.Procedure.Partial)
  | readCA_30002 («contextRequiresAnotherMeaning» : Bool)
  | readCA_30013 («input» : Bool × Bool)
  | readCA_30214 («input» : Unit)
  | readCA_32006 («input» : Bool)
  | readCA_32415 («input» : Bool)
  | readCA_32556 («input» : TaxLaw.Date × Option TaxLaw.Date)
  | readCA_38604 («input» : Bool)
  | readCA_38804 («input» : TaxLaw.Date × Option TaxLaw.Date)
  | readCA_40002 («contextRequiresAnotherMeaning» : Bool)
  | readCA_40114 («input» : Bool)
  | readCA_40177_3 («input» : Unit)
  | readCA_40177_4 («input» : TaxLaw.Procedure.AuditEnd)
  | readCA_40188 («input» : TaxLaw.Date × Option TaxLaw.Date)
  | readCA_41002 («contextRequiresAnotherMeaning» : Bool)
  | readCA_41005 («input» : Bool × Bool)
  | readCA_41103 («input» : Bool)
  | readCA_41143_8 («input» : TaxLaw.Date × Option TaxLaw.Date)
  | readCA_43004 («input» : Bool)
  | readCA_43009 («input» : Bool × Bool)
  | readCA_43054 («input» : String)
  | readCA_43056 («input» : String)
  deriving Repr, ToJson, FromJson

inductive EnactProcedureValue where
  | test (value : SourceReading.Decision (Bool))
  | outCA_13616 (value : SourceReading.Decision (Nat × String))
  | outCA_2927_6 (value : SourceReading.Decision (Bool × Option (Nat × Nat × Nat)))
  | instruction (value : SourceReading.Decision (String))
  | outCA_32556 (value : SourceReading.Decision (TaxLaw.Date))
  | outCA_40177_3 (value : SourceReading.Decision (String × List TaxLaw.Procedure.Material))
  | outCA_40177_4 (value : SourceReading.Decision (TaxLaw.Procedure.AuditBill))
  deriving Repr, ToJson, DecidableEq

def enactProcedurePlan : EnactProcedureInput → Plan EnactProcedureValue
  | .readCA_11202 x =>
    ⟨"11202",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:11202@RTC11202.194141","2ddcca2fd005f21cced72d32d06cb84861f4fa48ef424185ba2f9e55edf4a329"⟩ (Procedure.definitions )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:11202@RTC11202.194141","2ddcca2fd005f21cced72d32d06cb84861f4fa48ef424185ba2f9e55edf4a329"⟩,x))]⟩
  | .readCA_11205 x =>
    ⟨"11205",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:11205@RTC11205.194141","95c0078d7128e510d9debea961492f44c12c570bfccad27c9ef74f03edbe0bfa"⟩ (Procedure.territory )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:11205@RTC11205.194141","95c0078d7128e510d9debea961492f44c12c570bfccad27c9ef74f03edbe0bfa"⟩,x))]⟩
  | .readCA_11523 x =>
    ⟨"11523",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:11523@RTC11523.198749820","43156ffc5a07500f2d3565746205250502478ff5a64230110ec8d15f7483b0c4"⟩ (Procedure.releaseCertificate )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:11523@RTC11523.198749820","43156ffc5a07500f2d3565746205250502478ff5a64230110ec8d15f7483b0c4"⟩,x))]⟩
  | .readCA_11574_5 x =>
    ⟨"11574.5",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:11574.5@RTC11574.5.1957808","27b60aa88e0944d242c31677e83ae43aca162c94fe97c719696ab77449a3b57d"⟩ (Procedure.lostDemands )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:11574.5@RTC11574.5.1957808","27b60aa88e0944d242c31677e83ae43aca162c94fe97c719696ab77449a3b57d"⟩,x))]⟩
  | .readCA_13616 x =>
    ⟨"13616",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:13616@RTC13616.1996872150","7109e63a297d742b85f93d0369589aab810baf57b45ab3eb8fe8eec6c736f8e0"⟩ (Procedure.advanceCosts )) .outCA_13616
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:13616@RTC13616.1996872150","7109e63a297d742b85f93d0369589aab810baf57b45ab3eb8fe8eec6c736f8e0"⟩,x))]⟩
  | .readCA_16701 x =>
    ⟨"16701",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:16701@RTC16701.19771079","f193be022ce014fe3c3b24db58ca92b38f23cc237b5188186462d094953f402a"⟩ (Procedure.definitions )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:16701@RTC16701.19771079","f193be022ce014fe3c3b24db58ca92b38f23cc237b5188186462d094953f402a"⟩,x))]⟩
  | .readCA_2927_6 x =>
    ⟨"2927.6",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:2927.6@RTC2927.6.1979242","7b3f1e874ec3e2039fb9011acfa8b64ec66aa3e4a886a8e0d92d6f8613187c4d"⟩ (Procedure.partialAllowed )) .outCA_2927_6
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:2927.6@RTC2927.6.1979242","7b3f1e874ec3e2039fb9011acfa8b64ec66aa3e4a886a8e0d92d6f8613187c4d"⟩,x))]⟩
  | .readCA_30002 x =>
    ⟨"30002",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:30002@RTC30002.19591040","4ef2ab0faa50e6b280974b89dd4d1998645f937942153dfd54a389db75a2f5b0"⟩ (Procedure.definitions )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:30002@RTC30002.19591040","4ef2ab0faa50e6b280974b89dd4d1998645f937942153dfd54a389db75a2f5b0"⟩,x))]⟩
  | .readCA_30013 x =>
    ⟨"30013",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:30013@RTC30013.19591040","f1efadf27edf7a35a7a568d0327265c0a0fd07ad28581da25cf25c06db7b5d9f"⟩ (Procedure.territory )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:30013@RTC30013.19591040","f1efadf27edf7a35a7a568d0327265c0a0fd07ad28581da25cf25c06db7b5d9f"⟩,x))]⟩
  | .readCA_30214 x =>
    ⟨"30214",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:30214@RTC30214.200389010","d022b40e3c353245ffabc486c05a316c9e9e7ad644e4746599afc32ab408d2b1"⟩ (Procedure.cumulative )) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:30214@RTC30214.200389010","d022b40e3c353245ffabc486c05a316c9e9e7ad644e4746599afc32ab408d2b1"⟩,x))]⟩
  | .readCA_32006 x =>
    ⟨"32006",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:32006@RTC32006.19551842","04ee43fdd017a82f82904789cd921275f838234de07571a4aa69233ca7ccdbc6"⟩ (Procedure.continuation )) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:32006@RTC32006.19551842","04ee43fdd017a82f82904789cd921275f838234de07571a4aa69233ca7ccdbc6"⟩,x))]⟩
  | .readCA_32415 x =>
    ⟨"32415",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:32415@RTC32415.19551842","d5b073e52572544d13653804ab3d6e24cc312db23fe41ed5908f8630c4df41a3"⟩ (Procedure.lostDemands )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:32415@RTC32415.19551842","d5b073e52572544d13653804ab3d6e24cc312db23fe41ed5908f8630c4df41a3"⟩,x))]⟩
  | .readCA_32556 x =>
    ⟨"32556",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:32556@RTC32556.1986136136","27c5660b945a482934c4fe81f1ae7e1116f1e49f196e8aed68b6d6b30adc1226"⟩ (Procedure.prosecution true)) .outCA_32556
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:32556@RTC32556.1986136136","27c5660b945a482934c4fe81f1ae7e1116f1e49f196e8aed68b6d6b30adc1226"⟩,x))]⟩
  | .readCA_38604 x =>
    ⟨"38604",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:38604@RTC38604.1976176","7e1baa5d0bc2ffda9ab54447445642ac66273e0c579d9971d2ae8d6eab3179ae"⟩ (Procedure.lostDemands )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:38604@RTC38604.1976176","7e1baa5d0bc2ffda9ab54447445642ac66273e0c579d9971d2ae8d6eab3179ae"⟩,x))]⟩
  | .readCA_38804 x =>
    ⟨"38804",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:38804@RTC38804.1976176","ad7d0c9e3db9b2ae14180f56ac047023748cb24c62045404f73bcc43f26389b8"⟩ (Procedure.prosecution false)) .outCA_32556
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:38804@RTC38804.1976176","ad7d0c9e3db9b2ae14180f56ac047023748cb24c62045404f73bcc43f26389b8"⟩,x))]⟩
  | .readCA_40002 x =>
    ⟨"40002",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:40002@RTC40002.1974991","2b5be76443bfc2f369aab04537ff8f24d1c4b100ba817309f5266464bbfb69c0"⟩ (Procedure.definitions )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:40002@RTC40002.1974991","2b5be76443bfc2f369aab04537ff8f24d1c4b100ba817309f5266464bbfb69c0"⟩,x))]⟩
  | .readCA_40114 x =>
    ⟨"40114",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:40114@RTC40114.1974991","89170e309a34e0c5dc21787eeba45394102039d65a31c9761bb17f8e6c67fa12"⟩ (Procedure.lostDemands )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:40114@RTC40114.1974991","89170e309a34e0c5dc21787eeba45394102039d65a31c9761bb17f8e6c67fa12"⟩,x))]⟩
  | .readCA_40177_3 x =>
    ⟨"40177.3",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:40177.3@RTC40177.3.201410524","d5347176409bd301e18f96c81d8d1d70605d601e1ef2410440509b5f28df20b0"⟩ (Procedure.unrestricted "40174" [.records,.meters,.equipment])) .outCA_40177_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:40177.3@RTC40177.3.201410524","d5347176409bd301e18f96c81d8d1d70605d601e1ef2410440509b5f28df20b0"⟩,x))]⟩
  | .readCA_40177_4 x =>
    ⟨"40177.4",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:40177.4@RTC40177.4.201410525","b380fc88d977f4f8dfd67212b470d900de5e50d93f49cdce2b835ccf16b6b779"⟩ (Procedure.auditEnd )) .outCA_40177_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:40177.4@RTC40177.4.201410525","b380fc88d977f4f8dfd67212b470d900de5e50d93f49cdce2b835ccf16b6b779"⟩,x))]⟩
  | .readCA_40188 x =>
    ⟨"40188",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:40188@RTC40188.1986136137","3d7f495dd7b2298b202d056ae5826aeefdfab8672bafec72eb22bd67d5da9ff2"⟩ (Procedure.prosecution true)) .outCA_32556
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:40188@RTC40188.1986136137","3d7f495dd7b2298b202d056ae5826aeefdfab8672bafec72eb22bd67d5da9ff2"⟩,x))]⟩
  | .readCA_41002 x =>
    ⟨"41002",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:41002@RTC41002.1976443","ca5034c50c29e40bbe956fcd5d820cf117ab99524735f5677e7910e7f85f9d74"⟩ (Procedure.definitions )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:41002@RTC41002.1976443","ca5034c50c29e40bbe956fcd5d820cf117ab99524735f5677e7910e7f85f9d74"⟩,x))]⟩
  | .readCA_41005 x =>
    ⟨"41005",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:41005@RTC41005.1974443","1f2654e3a547e77d4076d615b2e1f15b2189d1fec0f0bd1810e57275a289dfd3"⟩ (Procedure.territory )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:41005@RTC41005.1974443","1f2654e3a547e77d4076d615b2e1f15b2189d1fec0f0bd1810e57275a289dfd3"⟩,x))]⟩
  | .readCA_41103 x =>
    ⟨"41103",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:41103@RTC41103.1976443","761872cc1f53bf8b6f488508b7ad98505e41eaa01466ce33afdda677f75634dc"⟩ (Procedure.lostDemands )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:41103@RTC41103.1976443","761872cc1f53bf8b6f488508b7ad98505e41eaa01466ce33afdda677f75634dc"⟩,x))]⟩
  | .readCA_41143_8 x =>
    ⟨"41143.8",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:41143.8@RTC41143.8.1986136138","5ee7151a09f706e59e4b5fdf27a4107614dcfd1e6a5ff0c93d5d6ed0abec4211"⟩ (Procedure.prosecution true)) .outCA_32556
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:41143.8@RTC41143.8.1986136138","5ee7151a09f706e59e4b5fdf27a4107614dcfd1e6a5ff0c93d5d6ed0abec4211"⟩,x))]⟩
  | .readCA_43004 x =>
    ⟨"43004",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:43004@RTC43004.19817563","9743a73650c2aa9607ac113d0aba332f9c75f3156a512aec862998cecd3d90b0"⟩ (Procedure.continuation )) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:43004@RTC43004.19817563","9743a73650c2aa9607ac113d0aba332f9c75f3156a512aec862998cecd3d90b0"⟩,x))]⟩
  | .readCA_43009 x =>
    ⟨"43009",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:43009@RTC43009.19817563","3fece1ff8d3a187ea809529928c6b85ebd0091352ac6a44101b70bbbef1dd40e"⟩ (Procedure.territory )) .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:43009@RTC43009.19817563","3fece1ff8d3a187ea809529928c6b85ebd0091352ac6a44101b70bbbef1dd40e"⟩,x))]⟩
  | .readCA_43054 x =>
    ⟨"43054",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:43054@RTC43054.20217389","21fd2983477f1aaa592a60c03b6df5d0a19c20c46d41d7383915c5eb9b49cb91"⟩ (Procedure.feeCollection "25205.6" "CDTFA")) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:43054@RTC43054.20217389","21fd2983477f1aaa592a60c03b6df5d0a19c20c46d41d7383915c5eb9b49cb91"⟩,x))]⟩
  | .readCA_43056 x =>
    ⟨"43056",[SingleDecisionsLaw.singleArticle (Procedure.guarded ⟨"CA:43056@RTC43056.19967203","11f2e737423774548a6c9941ab9fecaebc209c40755683f4cc6a5929cd3f6ec7"⟩ (Procedure.feeCollection "105190" "board")) .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (⟨"CA:43056@RTC43056.19967203","11f2e737423774548a6c9941ab9fecaebc209c40755683f4cc6a5929cd3f6ec7"⟩,x))]⟩

def enactProcedureRule := readPlan enactProcedurePlan
theorem enactProcedure_cases (k : String) (x : EnactProcedureInput) (v : Judgments EnactProcedureValue) :
    resolve (enactProcedureRule k) x = some v ↔ permits (enactProcedureRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
