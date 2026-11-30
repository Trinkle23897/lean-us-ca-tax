import TaxLaw.SingleArticleOutcomes
import TaxLaw.DomicileElection
import TaxLaw.DomicilePanel
import TaxLaw.IndividualRules
import TaxLaw.LegacyAssess
import TaxLaw.LegacyCourt
import TaxLaw.LegacyDebt
import TaxLaw.LegacyFiling
import TaxLaw.LegacyLien
import TaxLaw.LegacyRefund
import TaxLaw.StateBequests
import TaxLaw.StateCompromise

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificEstateTest where
  | byCA_13411 («facts» : TaxLaw.Legacy.CreditComparison)
  | byCA_13502 («facts» : TaxLaw.Legacy.Return)
  | byCA_13517 («facts» : TaxLaw.Legacy.Inquiry)
  | byCA_13531 («facts» : TaxLaw.Legacy.Return)
  | byCA_13534 («facts» : TaxLaw.Legacy.Return)
  | byCA_13560 («facts» : TaxLaw.Legacy.ClaimDate)
  | byCA_13561 («facts» : TaxLaw.Legacy.ClaimDate)
  | byCA_13562 («facts» : TaxLaw.Legacy.ClaimDate)
  | byCA_13601 («facts» : TaxLaw.Legacy.Enforcement)
  | byCA_13615 («facts» : TaxLaw.Legacy.Enforcement)
  | byCA_13620 («facts» : TaxLaw.Legacy.Enforcement)
  | byCA_13622 («facts» : TaxLaw.Legacy.Enforcement)
  | byCA_13680 («facts» : TaxLaw.Legacy.Enforcement)
  | byCA_13810 («facts» : TaxLaw.Legacy.Compromise)
  | byCA_13820_7 («facts» : TaxLaw.Legacy.Compromise)
  | byCA_13820_9 («facts» : TaxLaw.Legacy.Domicile)
  | byCA_13820 («facts» : TaxLaw.Legacy.Panel)
  | byCA_13830_13 («facts» : TaxLaw.Legacy.Domicile)
  | byCA_13830_1 («facts» : TaxLaw.Legacy.Dispute)
  | byCA_13830_3 («facts» : TaxLaw.Legacy.Dispute)
  | byCA_13830_4 («facts» : TaxLaw.Legacy.Dispute)
  | byCA_13830_8 («facts» : TaxLaw.Legacy.Dispute)
  | byCA_14000 («facts» : TaxLaw.Legacy.Venue)
  | byCA_14001 («facts» : TaxLaw.Legacy.Venue)
  | byCA_14002 («facts» : TaxLaw.Legacy.Venue)
  deriving Repr, ToJson, FromJson

inductive SpecificEstateResult where
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_13502 (value : SourceReading.Decision (TaxLaw.Date × Bool))
  | resultCA_13531 (value : SourceReading.Decision (TaxLaw.Date))
  | resultCA_13534 (value : SourceReading.Decision (Nat × String × String))
  | resultCA_13562 (value : SourceReading.Decision (String × Nat))
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | resultCA_13810 (value : SourceReading.Decision (Bool × Nat × Option TaxLaw.Date))
  | resultCA_13830_1 (value : SourceReading.Decision (TaxLaw.Legacy.State × Bool))
  | resultCA_13830_4 (value : SourceReading.Decision (String × String))
  | resultCA_13830_8 (value : SourceReading.Decision (Bool × Bool))
  | resultCA_14000 (value : SourceReading.Decision (Option Nat × String))
  | resultCA_14001 (value : SourceReading.Decision (Option Nat))
  | resultCA_14002 (value : SourceReading.Decision (List Nat × Bool))
  deriving Repr, ToJson, DecidableEq

def specificEstatePlan : SpecificEstateTest → Plan SpecificEstateResult
  | .byCA_13411 x =>
    ⟨"13411",[singleArticle Legacy.amountFederal.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13502 x =>
    ⟨"13502",[singleArticle Legacy.extension.rule .resultCA_13502
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13517 x =>
    ⟨"13517",[singleArticle Legacy.estateUnbounded.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13531 x =>
    ⟨"13531",[singleArticle Legacy.payableAtDeath.rule .resultCA_13531
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13534 x =>
    ⟨"13534",[singleArticle Legacy.applies1998.rule .resultCA_13534
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13560 x =>
    ⟨"13560",[singleArticle Legacy.estateRefund.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13561 x =>
    ⟨"13561",[singleArticle Legacy.withinYear.rule .resultCA_13531
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13562 x =>
    ⟨"13562",[singleArticle Legacy.warrantRefund.rule .resultCA_13562
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13601 x =>
    ⟨"13601",[singleArticle Legacy.enforceEstate.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13615 x =>
    ⟨"13615",[singleArticle Legacy.lienWarrant.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13620 x =>
    ⟨"13620",[singleArticle Legacy.byWrit.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13622 x =>
    ⟨"13622",[singleArticle Legacy.freeWrit.rule .resultCA_13562
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13680 x =>
    ⟨"13680",[singleArticle Legacy.collectionLimit.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13810 x =>
    ⟨"13810",[singleArticle Legacy.interstate.rule .resultCA_13810
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13820_7 x =>
    ⟨"13820.7",[singleArticle Legacy.preservedTerms.rule .resultCA_13562
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13820_9 x =>
    ⟨"13820.9",[singleArticle Legacy.similar.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13820 x =>
    ⟨"13820",[singleArticle Legacy.voluntaryBoard.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13830_13 x =>
    ⟨"13830.13",[singleArticle Legacy.accepting.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13830_1 x =>
    ⟨"13830.1",[singleArticle Legacy.electing.rule .resultCA_13830_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13830_3 x =>
    ⟨"13830.3",[singleArticle Legacy.sendPanel.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13830_4 x =>
    ⟨"13830.4",[singleArticle Legacy.members.rule .resultCA_13830_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13830_8 x =>
    ⟨"13830.8",[singleArticle Legacy.finalOrExpires.rule .resultCA_13830_8
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_14000 x =>
    ⟨"14000",[singleArticle Legacy.underProbate.rule .resultCA_14000
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_14001 x =>
    ⟨"14001",[singleArticle Legacy.noProbate.rule .resultCA_14001
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_14002 x =>
    ⟨"14002",[singleArticle Legacy.firstInvoked.rule .resultCA_14002
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificEstateRule := readPlan specificEstatePlan
theorem specificEstate_cases (k : String) (x : SpecificEstateTest) (v : Judgments SpecificEstateResult) :
    resolve (specificEstateRule k) x = some v ↔ permits (specificEstateRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
