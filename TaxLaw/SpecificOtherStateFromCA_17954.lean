import TaxLaw.SingleArticleOutcomes
import TaxLaw.FranchiseOfAClub
import TaxLaw.SalesOfTransport
import TaxLaw.Team
import TaxLaw.Transport
import TaxLaw.TrustArrears
import TaxLaw.TrustReturn

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificOtherStateFromCA_17954Test where
  | byCA_17954 («facts» : TaxLaw.Team.Mixed)
  | byCA_6271 («facts» : TaxLaw.Transport.Scope)
  | byCA_6274 («facts» : TaxLaw.Transport.Flight)
  | byCA_6284 («facts» : TaxLaw.Transport.Transaction)
  | byCA_17743 («facts» : TaxLaw.TrustIncome.Situs)
  | byCA_17744 («facts» : TaxLaw.TrustIncome.Situs)
  | byCA_17779 («facts» : TaxLaw.TrustIncome.Arrears)
  deriving Repr, ToJson, FromJson

inductive SpecificOtherStateFromCA_17954Result where
  | resultCA_17954 (value : SourceReading.Decision (TaxLaw.Team.Method))
  | test (value : SourceReading.Decision (Bool))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | instruction (value : SourceReading.Decision (String))
  deriving Repr, ToJson, DecidableEq

def specificOtherStateFromCA_17954Plan : SpecificOtherStateFromCA_17954Test → Plan SpecificOtherStateFromCA_17954Result
  | .byCA_17954 x =>
    ⟨"17954",[singleArticle Team.mixed.rule .resultCA_17954
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6271 x =>
    ⟨"6271",[singleArticle Transport.construction.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6274 x =>
    ⟨"6274",[singleArticle Transport.aircraft.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_6284 x =>
    ⟨"6284",[singleArticle Transport.permitRule.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17743 x =>
    ⟨"17743",[singleArticle TrustIncome.byTrustee.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17744 x =>
    ⟨"17744",[singleArticle TrustIncome.byRecipient.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_17779 x =>
    ⟨"17779",[singleArticle TrustIncome.noSecondCharge.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificOtherStateFromCA_17954Rule := readPlan specificOtherStateFromCA_17954Plan
theorem specificOtherStateFromCA_17954_cases (k : String) (x : SpecificOtherStateFromCA_17954Test) (v : Judgments SpecificOtherStateFromCA_17954Result) :
    resolve (specificOtherStateFromCA_17954Rule k) x = some v ↔ permits (specificOtherStateFromCA_17954Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
