import TaxLaw.StatuteFormats
import TaxLaw.AnnualPeriod
import TaxLaw.DamageAwards
import TaxLaw.Installment
import TaxLaw.MethodChanges

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactAccountsInput where
  | readCA_17555 («input» : Bool × Bool)
  | readCA_17556 («input» : TaxLaw.Accounts.Change)
  | readCA_24661_4 («input» : Bool × TaxLaw.Alt.Accrual)
  | readCA_24668_1 («input» : Bool × Bool × Bool)
  | readCA_24673 («input» : Bool × Bool × Bool × Bool)
  | readCA_24679 («input» : Nat × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactAccountsValue where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | outCA_24661_4 (value : SourceReading.Decision (Option Nat))
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactAccountsPlan : EnactAccountsInput → Plan EnactAccountsValue
  | .readCA_17555 x =>
    ⟨"17555",[SingleDecisionsLaw.singleArticle Accounts.spouses.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17556 x =>
    ⟨"17556",[SingleDecisionsLaw.singleArticle Accounts.estatePeriod.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24661_4 x =>
    ⟨"24661.4",[SingleDecisionsLaw.singleArticle Accounts.creditCard.rule .outCA_24661_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24668_1 x =>
    ⟨"24668.1",[SingleDecisionsLaw.singleArticle Accounts.condemnation.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24673 x =>
    ⟨"24673",[SingleDecisionsLaw.singleArticle Accounts.boardPower.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24679 x =>
    ⟨"24679",[SingleDecisionsLaw.singleArticle Accounts.partialMonth.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactAccountsRule := readPlan enactAccountsPlan
theorem enactAccounts_cases (k : String) (x : EnactAccountsInput) (v : Judgments EnactAccountsValue) :
    resolve (enactAccountsRule k) x = some v ↔ permits (enactAccountsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
