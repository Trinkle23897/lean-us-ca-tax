import TaxLaw.StatuteFormats
import TaxLaw.AllowanceLimits
import TaxLaw.BusinessExpenses
import TaxLaw.DeductionOrder
import TaxLaw.DisallowedRental

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactExpenseInput where
  | readCA_17202 («input» : TaxLaw.Expense.Commute × Nat)
  | readCA_17204_2 («input» : TaxLaw.Expense.Gambling)
  | readCA_17222 («input» : TaxLaw.Expense.Charge × Nat × Nat)
  | readCA_17228 («input» : TaxLaw.Expense.Charge × Nat × Nat)
  | readCA_17240 («input» : TaxLaw.Expense.Charge × Nat × Nat)
  | readCA_17286 («input» : Bool × Nat)
  | readCA_17287 («input» : TaxLaw.Expense.Services)
  | readCA_24341 («input» : Int × Nat × Nat)
  | readCA_24343_8 («input» : TaxLaw.Expense.Charge × Nat × Nat)
  | readCA_24345_5 («input» : TaxLaw.Expense.Charge × Nat × Nat)
  | readCA_24345_6 («input» : TaxLaw.Expense.Charge × Nat × Nat)
  | readCA_24345_7 («input» : TaxLaw.Expense.Charge × Nat × Nat)
  | readCA_24370 («input» : Nat × Nat × Nat)
  | readCA_24421 («input» : Nat × Nat)
  | readCA_24441 («input» : TaxLaw.Expense.Fee × Nat)
  | readUS_226 («input» : TaxLaw.Expense.Obligation)
  | readUS_280E («input» : TaxLaw.Expense.Regulated)
  deriving Repr, ToJson, FromJson

inductive EnactExpenseValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_17286 (value : SourceReading.Decision (String × Nat))
  | instruction (value : SourceReading.Decision (String))
  | signedAmountOrCount (value : SourceReading.Decision (Int))
  | outUS_226 (value : SourceReading.Decision (Nat × Bool × Nat))
  | outUS_280E (value : SourceReading.Decision (Nat × Nat))
  deriving Repr, ToJson, DecidableEq

def enactExpensePlan : EnactExpenseInput → Plan EnactExpenseValue
  | .readCA_17202 x =>
    ⟨"17202",[SingleDecisionsLaw.singleArticle Expense.cashOut.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17204_2 x =>
    ⟨"17204.2",[SingleDecisionsLaw.singleArticle Expense.wagering.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17222 x =>
    ⟨"17222",[SingleDecisionsLaw.singleArticle Expense.withholding.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17228 x =>
    ⟨"17228",[SingleDecisionsLaw.singleArticle Expense.team.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17240 x =>
    ⟨"17240",[SingleDecisionsLaw.singleArticle Expense.levy.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17286 x =>
    ⟨"17286",[SingleDecisionsLaw.singleArticle Expense.unlawful.rule .outCA_17286
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17287 x =>
    ⟨"17287",[SingleDecisionsLaw.singleArticle Expense.stateServices.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24341 x =>
    ⟨"24341",[SingleDecisionsLaw.singleArticle Expense.net.rule .signedAmountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24343_8 x =>
    ⟨"24343.8",[SingleDecisionsLaw.singleArticle Expense.ownerCompany.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24345_5 x =>
    ⟨"24345.5",[SingleDecisionsLaw.singleArticle Expense.companyLevy.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24345_6 x =>
    ⟨"24345.6",[SingleDecisionsLaw.singleArticle Expense.repurchase.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24345_7 x =>
    ⟨"24345.7",[SingleDecisionsLaw.singleArticle Expense.drugCharge.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24370 x =>
    ⟨"24370",[SingleDecisionsLaw.singleArticle Expense.mutualSavings.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24421 x =>
    ⟨"24421",[SingleDecisionsLaw.singleArticle Expense.barredItems.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24441 x =>
    ⟨"24441",[SingleDecisionsLaw.singleArticle Expense.corpRecoupment.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_226 x =>
    ⟨"US:226",[SingleDecisionsLaw.singleArticle Expense.decedent.rule .outUS_226
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_280E x =>
    ⟨"US:280E",[SingleDecisionsLaw.singleArticle Expense.refusal.rule .outUS_280E
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactExpenseRule := readPlan enactExpensePlan
theorem enactExpense_cases (k : String) (x : EnactExpenseInput) (v : Judgments EnactExpenseValue) :
    resolve (enactExpenseRule k) x = some v ↔ permits (enactExpenseRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
