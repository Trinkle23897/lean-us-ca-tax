import TaxLaw.StatuteFormats
import TaxLaw.HearingOfficer
import TaxLaw.JointBoards
import TaxLaw.LastEqualized

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactCountyEqualizationInput where
  | readCA_1641 («input» : TaxLaw.CountyEqualization.Referral)
  | readCA_1716 («necessaryBoth» : Bool) («certifiedToStateBoard» : Bool)
  | readCA_1753 («input» : List Nat)
  | readCA_1756 («input» : Nat)
  | readCA_2050 («input» : Bool × TaxLaw.CountyEqualization.RollHistory)
  | readCA_2052 («input» : TaxLaw.CountyEqualization.RollHistory)
  | readCA_2053 («input» : TaxLaw.CountyEqualization.RollHistory)
  | readCA_2055 («input» : TaxLaw.CountyEqualization.RollHistory)
  deriving Repr, ToJson, FromJson

inductive EnactCountyEqualizationValue where
  | outCA_1641 (value : SourceReading.Decision (Except String TaxLaw.CountyEqualization.PanelAction))
  | outCA_1716 (value : SourceReading.Decision (Option (List String)))
  | test (value : SourceReading.Decision (Bool))
  | outCA_2050 (value : SourceReading.Decision (Except String TaxLaw.CountyEqualization.Current))
  deriving Repr, ToJson, DecidableEq

def enactCountyEqualizationPlan : EnactCountyEqualizationInput → Plan EnactCountyEqualizationValue
  | .readCA_1641 x =>
    ⟨"1641",[SingleDecisionsLaw.singleArticle CountyEqualization.establish.rule .outCA_1641
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_1716 x1 x2 =>
    ⟨"1716",[SingleDecisionsLaw.singleArticle CountyEqualization.commission.rule .outCA_1716
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_1753 x =>
    ⟨"1753",[SingleDecisionsLaw.singleArticle CountyEqualization.representation.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_1756 x =>
    ⟨"1756",[SingleDecisionsLaw.singleArticle CountyEqualization.sunset.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_2050 x =>
    ⟨"2050",[SingleDecisionsLaw.singleArticle CountyEqualization.ascertain.rule .outCA_2050
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_2052 x =>
    ⟨"2052",[SingleDecisionsLaw.singleArticle CountyEqualization.lastRoll.rule .outCA_2050
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_2053 x =>
    ⟨"2053",[SingleDecisionsLaw.singleArticle CountyEqualization.after1841.rule .outCA_2050
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_2055 x =>
    ⟨"2055",[SingleDecisionsLaw.singleArticle CountyEqualization.afterAdjournment.rule .outCA_2050
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactCountyEqualizationRule := readPlan enactCountyEqualizationPlan
theorem enactCountyEqualization_cases (k : String) (x : EnactCountyEqualizationInput) (v : Judgments EnactCountyEqualizationValue) :
    resolve (enactCountyEqualizationRule k) x = some v ↔ permits (enactCountyEqualizationRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
