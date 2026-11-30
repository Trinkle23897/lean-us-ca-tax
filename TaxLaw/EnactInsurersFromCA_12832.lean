import TaxLaw.StatuteFormats
import TaxLaw.CarrierEnforce
import TaxLaw.CarrierRefund
import TaxLaw.CarrierScope
import TaxLaw.CarrierSuit
import TaxLaw.CarrierTax
import TaxLaw.ForeignPolicy
import TaxLaw.IndividualRules

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactInsurersFromCA_12832Input where
  | readCA_12832 («input» : Bool × Bool × Bool)
  | readCA_12980 («input» : TaxLaw.Insurers.Demand × TaxLaw.Date)
  | readCA_12981 («input» : Nat)
  | readCA_12982 («input» : Bool)
  | readCA_12983_5 («input» : TaxLaw.Date × TaxLaw.Date)
  | readCA_13105 («input» : Bool)
  | readCA_13107 («input» : TaxLaw.Procedure.JudgmentInterest × Bool)
  | readCA_13153 («input» : TaxLaw.Insurers.Carrier × Nat)
  | readCA_13170 («input» : TaxLaw.Insurers.Office × Bool)
  | readCA_13221 («input» : Nat × Nat × Nat)
  | readUS_4374 («input» : Bool × Bool)
  | readCA_12205 («input» : Nat × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactInsurersFromCA_12832Value where
  | outCA_12832 (value : SourceReading.Decision (String × Option (Nat × Nat × String)))
  | test (value : SourceReading.Decision (Bool))
  | outCA_12981 (value : SourceReading.Decision (Nat × String))
  | instruction (value : SourceReading.Decision (String))
  | outCA_13107 (value : SourceReading.Decision (Nat × Nat × Nat × String))
  | outCA_13153 (value : SourceReading.Decision (Nat × Nat × String))
  | outCA_13170 (value : SourceReading.Decision (TaxLaw.Insurers.Office × String))
  | outCA_13221 (value : SourceReading.Decision (Nat × Nat × Nat))
  deriving Repr, ToJson, DecidableEq

def enactInsurersFromCA_12832Plan : EnactInsurersFromCA_12832Input → Plan EnactInsurersFromCA_12832Value
  | .readCA_12832 x =>
    ⟨"12832",[SingleDecisionsLaw.singleArticle Insurers.barredBusiness.rule .outCA_12832
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12980 x =>
    ⟨"12980",[SingleDecisionsLaw.singleArticle Insurers.waiverDemand.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12981 x =>
    ⟨"12981",[SingleDecisionsLaw.singleArticle Insurers.denialNotice.rule .outCA_12981
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12982 x =>
    ⟨"12982",[SingleDecisionsLaw.singleArticle Insurers.commissionerReceives.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12983_5 x =>
    ⟨"12983.5",[SingleDecisionsLaw.singleArticle Insurers.withinNinety.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13105 x =>
    ⟨"13105",[SingleDecisionsLaw.singleArticle Insurers.actionExpired.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13107 x =>
    ⟨"13107",[SingleDecisionsLaw.singleArticle Insurers.judgementInterest.rule .outCA_13107
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13153 x =>
    ⟨"13153",[SingleDecisionsLaw.singleArticle Insurers.compensationDeposit.rule .outCA_13153
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13170 x =>
    ⟨"13170",[SingleDecisionsLaw.singleArticle Insurers.withinPower.rule .outCA_13170
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13221 x =>
    ⟨"13221",[SingleDecisionsLaw.singleArticle Insurers.preference.rule .outCA_13221
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_4374 x =>
    ⟨"US:4374",[SingleDecisionsLaw.singleArticle Insurers.exciseObligation.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_12205 x =>
    ⟨"12205",[SingleDecisionsLaw.singleArticle Insurers.feasibility.rule .outCA_12981
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactInsurersFromCA_12832Rule := readPlan enactInsurersFromCA_12832Plan
theorem enactInsurersFromCA_12832_cases (k : String) (x : EnactInsurersFromCA_12832Input) (v : Judgments EnactInsurersFromCA_12832Value) :
    resolve (enactInsurersFromCA_12832Rule k) x = some v ↔ permits (enactInsurersFromCA_12832Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
