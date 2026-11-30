import TaxLaw.StatuteFormats
import TaxLaw.DomicileElection
import TaxLaw.DomicilePanel
import TaxLaw.EstateAdministration
import TaxLaw.Generations
import TaxLaw.IndividualRules
import TaxLaw.LegacyAssess
import TaxLaw.LegacyCourt
import TaxLaw.LegacyFiling
import TaxLaw.StateCompromise

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactLegacyFromCA_13820_13Input where
  | readCA_13820_13 («input» : TaxLaw.Legacy.Domicile × TaxLaw.Date)
  | readCA_13820_1 («input» : TaxLaw.Legacy.Panel × Bool)
  | readCA_13820_2 («input» : Bool × TaxLaw.Legacy.Compel)
  | readCA_13820_3 («p» : TaxLaw.Legacy.Panel) («d» : Bool)
  | readCA_13820_4 («p» : TaxLaw.Legacy.Panel) («subpoena» : Bool)
  | readCA_13820_5 («input» : Bool × Nat)
  | readCA_13820_6 («input» : Bool × Nat × Nat × Nat × Nat × Nat)
  | readCA_13820_8 («input» : Bool × Bool)
  | readCA_13830_10 («input» : Bool × Nat)
  | readCA_13830_11 («unusedField1» : Bool) («s» : TaxLaw.Legacy.Compromise)
  | readCA_13830_12 («input» : Bool × Nat × Nat × Nat × Nat × Nat)
  | readCA_13830_2 («input» : TaxLaw.Legacy.Dispute × TaxLaw.Legacy.Compromise)
  | readCA_13830_5 («input» : TaxLaw.Legacy.Parties)
  | readCA_13830_6 («input» : Bool × TaxLaw.Legacy.Compel)
  | readCA_13830_9 («input» : Bool × Bool)
  | readCA_14010 («input» : TaxLaw.Legacy.CivilMatter × Bool × Bool)
  | readCA_14011 («input» : Bool × Bool)
  | readCA_14012 («input» : TaxLaw.Legacy.CivilMatter × Bool)
  | readCA_14013 («controller» : Bool) («state» : Bool) («coveredAct» : Bool)
  | readCA_14204 («unusedField1» : Bool) («unusedField2» : Bool) («countyOfHearing» : Nat)
  | readCA_14205 («input» : Bool × Bool)
  | readCA_14206 («unusedField1» : Bool) («fixedByController» : Nat) («travelAndOther» : Nat)
  | readCA_14252 («input» : TaxLaw.Legacy.Secret)
  | readCA_14301 («unusedField1» : Bool) («amountReceivedByTreasurer» : Nat)
  | readCA_16703 («input» : Bool × Option TaxLaw.GST.Event)
  | readCA_16704 («input» : Nat × Nat)
  | readCA_16722 («unusedField1» : Bool) («prior» : Nat) («changed» : Nat)
  | readCA_16732 («input» : TaxLaw.Legacy.Correction)
  deriving Repr, ToJson, FromJson

inductive EnactLegacyFromCA_13820_13Value where
  | test (value : SourceReading.Decision (Bool))
  | outCA_13820_1 (value : SourceReading.Decision (String × String))
  | outCA_13820_2 (value : SourceReading.Decision (String × Bool))
  | outCA_13820_5 (value : SourceReading.Decision (String × Nat × Bool))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_13820_8 (value : SourceReading.Decision (TaxLaw.Legacy.Picks × String))
  | outCA_13830_11 (value : SourceReading.Decision (Bool × Nat × Option Nat))
  | outCA_13830_2 (value : SourceReading.Decision (Nat × Option Nat))
  | instruction (value : SourceReading.Decision (String))
  | outCA_14013 (value : SourceReading.Decision (Bool × Bool))
  | outCA_14204 (value : SourceReading.Decision (String × Nat))
  | outCA_16722 (value : SourceReading.Decision (String × Bool × Int))
  deriving Repr, ToJson, DecidableEq

def enactLegacyFromCA_13820_13Plan : EnactLegacyFromCA_13820_13Input → Plan EnactLegacyFromCA_13820_13Value
  | .readCA_13820_13 x =>
    ⟨"13820.13",[SingleDecisionsLaw.singleArticle Legacy.eachEstate.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13820_1 x =>
    ⟨"13820.1",[SingleDecisionsLaw.singleArticle Legacy.partiesToBeHeard.rule .outCA_13820_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13820_2 x =>
    ⟨"13820.2",[SingleDecisionsLaw.singleArticle Legacy.subpoena.rule .outCA_13820_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13820_3 x1 x2 =>
    ⟨"13820.3",[SingleDecisionsLaw.singleArticle Legacy.domicileFinal.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_13820_4 x1 x2 =>
    ⟨"13820.4",[SingleDecisionsLaw.singleArticle Legacy.panelDecides.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_13820_5 x =>
    ⟨"13820.5",[SingleDecisionsLaw.singleArticle Legacy.copyRecord.rule .outCA_13820_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13820_6 x =>
    ⟨"13820.6",[SingleDecisionsLaw.singleArticle Legacy.tenInterest.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13820_8 x =>
    ⟨"13820.8",[SingleDecisionsLaw.singleArticle Legacy.voluntaryPay.rule .outCA_13820_8
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13830_10 x =>
    ⟨"13830.10",[SingleDecisionsLaw.singleArticle Legacy.copyDecision.rule .outCA_13820_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13830_11 x1 x2 =>
    ⟨"13830.11",[SingleDecisionsLaw.singleArticle Legacy.settleBeforeEnd.rule .outCA_13830_11
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_13830_12 x =>
    ⟨"13830.12",[SingleDecisionsLaw.singleArticle Legacy.twelveCombined.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13830_2 x =>
    ⟨"13830.2",[SingleDecisionsLaw.singleArticle Legacy.earlySettlement.rule .outCA_13830_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13830_5 x =>
    ⟨"13830.5",[SingleDecisionsLaw.singleArticle Legacy.whoHeard.rule .outCA_13820_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13830_6 x =>
    ⟨"13830.6",[SingleDecisionsLaw.singleArticle Legacy.electionSubpoena.rule .outCA_13820_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13830_9 x =>
    ⟨"13830.9",[SingleDecisionsLaw.singleArticle Legacy.electionPay.rule .outCA_13820_8
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_14010 x =>
    ⟨"14010",[SingleDecisionsLaw.singleArticle Legacy.governed.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_14011 x =>
    ⟨"14011",[SingleDecisionsLaw.singleArticle Legacy.relief.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_14012 x =>
    ⟨"14012",[SingleDecisionsLaw.singleArticle Legacy.limitations.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_14013 x1 x2 x3 =>
    ⟨"14013",[SingleDecisionsLaw.singleArticle Legacy.noCourtCharge.rule .outCA_14013
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_14204 x1 x2 x3 =>
    ⟨"14204",[SingleDecisionsLaw.singleArticle Legacy.compel.rule .outCA_14204
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_14205 x =>
    ⟨"14205",[SingleDecisionsLaw.singleArticle Legacy.examine.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_14206 x1 x2 x3 =>
    ⟨"14206",[SingleDecisionsLaw.singleArticle Legacy.fees.rule .outCA_14204
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_14252 x =>
    ⟨"14252",[SingleDecisionsLaw.singleArticle Legacy.allowOfficial.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_14301 x1 x2 =>
    ⟨"14301",[SingleDecisionsLaw.singleArticle Legacy.estateFund.rule .outCA_14204
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_16703 x =>
    ⟨"16703",[SingleDecisionsLaw.singleArticle Legacy.original.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_16704 x =>
    ⟨"16704",[SingleDecisionsLaw.singleArticle Legacy.gstFederal.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_16722 x1 x2 x3 =>
    ⟨"16722",[SingleDecisionsLaw.singleArticle Legacy.reviseGST.rule .outCA_16722
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_16732 x =>
    ⟨"16732",[SingleDecisionsLaw.singleArticle Legacy.gstFix.rule .outCA_14204
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactLegacyFromCA_13820_13Rule := readPlan enactLegacyFromCA_13820_13Plan
theorem enactLegacyFromCA_13820_13_cases (k : String) (x : EnactLegacyFromCA_13820_13Input) (v : Judgments EnactLegacyFromCA_13820_13Value) :
    resolve (enactLegacyFromCA_13820_13Rule k) x = some v ↔ permits (enactLegacyFromCA_13820_13Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
