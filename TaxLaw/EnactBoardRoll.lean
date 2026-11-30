import TaxLaw.StatuteFormats
import TaxLaw.BoardEscape
import TaxLaw.BoardPetition
import TaxLaw.BoardProperty

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactBoardRollInput where
  | readCA_723_1 («unitary» : Bool) («bothAgree» : Bool) («railway» : Bool)
  | readCA_731 («input» : TaxLaw.BoardRoll.Petition)
  | readCA_732 («input» : TaxLaw.BoardRoll.Petition)
  | readCA_745 («c» : TaxLaw.BoardRoll.RollKind) («sitsIn» : List Nat)
  | readCA_746 («input» : TaxLaw.BoardRoll.Petition)
  | readCA_829 («otherwiseValid» : Bool) («noDemand» : Bool) («notSecured» : Bool)
  | readCA_862 («input» : TaxLaw.BoardRoll.Audit)
  | readCA_866 («escapeYear» : Nat) («cause» : TaxLaw.BoardRoll.ErrorBasis)
  deriving Repr, ToJson, FromJson

inductive EnactBoardRollValue where
  | outCA_723_1 (value : SourceReading.Decision (TaxLaw.BoardRoll.RollKind))
  | outCA_731 (value : SourceReading.Decision (Except String TaxLaw.BoardRoll.Finding))
  | outCA_745 (value : SourceReading.Decision (Option (List Nat)))
  | test (value : SourceReading.Decision (Bool))
  | outCA_862 (value : SourceReading.Decision (Except String TaxLaw.BoardRoll.Correction))
  | outCA_866 (value : SourceReading.Decision (California.Date))
  deriving Repr, ToJson, DecidableEq

def enactBoardRollPlan : EnactBoardRollInput → Plan EnactBoardRollValue
  | .readCA_723_1 x1 x2 x3 =>
    ⟨"723.1",[SingleDecisionsLaw.singleArticle BoardRoll.operating.rule .outCA_723_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_731 x =>
    ⟨"731",[SingleDecisionsLaw.singleArticle BoardRoll.unitaryMail.rule .outCA_731
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_732 x =>
    ⟨"732",[SingleDecisionsLaw.singleArticle BoardRoll.otherMail.rule .outCA_731
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_745 x1 x2 =>
    ⟨"745",[SingleDecisionsLaw.singleArticle BoardRoll.countyAllocation.rule .outCA_745
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_746 x =>
    ⟨"746",[SingleDecisionsLaw.singleArticle BoardRoll.allocatedNotice.rule .outCA_731
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_829 x1 x2 x3 =>
    ⟨"829",[SingleDecisionsLaw.singleArticle BoardRoll.preserveValidity.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_862 x =>
    ⟨"862",[SingleDecisionsLaw.singleArticle BoardRoll.underreported.rule .outCA_862
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_866 x1 x2 =>
    ⟨"866",[SingleDecisionsLaw.singleArticle BoardRoll.period.rule .outCA_866
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩

def enactBoardRollRule := readPlan enactBoardRollPlan
theorem enactBoardRoll_cases (k : String) (x : EnactBoardRollInput) (v : Judgments EnactBoardRollValue) :
    resolve (enactBoardRollRule k) x = some v ↔ permits (enactBoardRollRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
