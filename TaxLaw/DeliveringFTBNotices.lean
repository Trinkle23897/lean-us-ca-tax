import TaxLaw.ReadingEveryParagraph
import TaxLaw.CaliforniaProcedureScope
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
-- Use address equality facts instead of collecting addresses.
structure PostalDelivery where
  firstClassPostagePrepaid : Bool
  actExpresslyProvidesOtherwise : Bool
  sentToLastReturnAddress : Bool
  clearAndConciseDifferentAddressNotifiedByWritingOrElectronically : Bool
  sentToNotified : Bool
  ftbOtherAddressBelievedMostCurrent : Bool
  sentToBelievedCurrent : Bool
  deriving Repr,ToJson,FromJson

def lastKnown (p : PostalDelivery) : Option Bool :=
   match p.clearAndConciseDifferentAddressNotifiedByWritingOrElectronically,p.ftbOtherAddressBelievedMostCurrent with
   | false,false => some p.sentToLastReturnAddress
   | true,false => some p.sentToNotified
   | false,true => some p.sentToBelievedCurrent
   | true,true => if p.sentToNotified == p.sentToBelievedCurrent then some p.sentToNotified else none

structure ElectronicDelivery where
  ftbRegulationsApplyAndMessageInScope : Bool
  taxpayerOrAuthorizedRepresentativeRequested : Bool
  adverseRamificationsExplainedBeforeConsent : Bool
  usedDesignatedChannelAndSecureFolder : Bool
  taxpayerToFTB : Bool
  advisedPlainlyOfPossibleLossOfRights : Bool
  deriving Repr,ToJson,FromJson

def authorizedChannel (n : ElectronicDelivery) :=
   n.ftbRegulationsApplyAndMessageInScope && n.taxpayerOrAuthorizedRepresentativeRequested &&
     n.usedDesignatedChannelAndSecureFolder

inductive FTBNotice where
  | lastAddress (letter : PostalDelivery)
  | secureFolder (notification : ElectronicDelivery)
  deriving Repr,ToJson,FromJson

def notice18416 : FTBNotice → Plan ProcessEffect
  | .lastAddress x =>
    let known := lastKnown x
    ⟨"18416",[
      [directs x.firstClassPostagePrepaid x.actExpresslyProvidesOtherwise "Authorized form of notice."],
      [clause (known=some true) False .suffice],
      [clause known.isNone False .needFacts,clause known.isSome False (.condition (known.getD false))]]⟩
  | .secureFolder e =>
    let use := authorizedChannel e
    ⟨"18416.5",[
      [directs True False "FTB may establish voluntary secure communications by regulation.",
       clause e.taxpayerOrAuthorizedRepresentativeRequested False
          (.condition e.adverseRamificationsExplainedBeforeConsent)],
      [directs (use ∧ ¬e.taxpayerToFTB) False "Electronic notification complies with §§19542 and 19542.1.",
       clause (use ∧ ¬e.taxpayerToFTB) False (.condition e.advisedPlainlyOfPossibleLossOfRights)],
      [directs use False "Treat communication, including the taxpayer's protest, as U.S. mail postage prepaid."]]⟩

theorem later_notice_controls (l : PostalDelivery)
    (changed : l.clearAndConciseDifferentAddressNotifiedByWritingOrElectronically)
    (other : l.ftbOtherAddressBelievedMostCurrent=false) :
    lastKnown l=some l.sentToNotified := by simp [lastKnown,changed,other]

theorem either_direction (n : ElectronicDelivery) (direction : Bool) :
    authorizedChannel {n with taxpayerToFTB:=direction}=authorizedChannel n := rfl


abbrev FTBNoticeOutcome := Judgments ProcessEffect
abbrev ftbCommunicationRule := readPlan notice18416

theorem ftbCommunication_cases (k : String) (x : FTBNotice) (v : FTBNoticeOutcome) :
    resolve (ftbCommunicationRule k) x=some v ↔ permits (ftbCommunicationRule k) x v :=
  prescribed_effect (ftbCommunicationRule k) x v
end TaxLaw.HouseholdCreditsLaw
