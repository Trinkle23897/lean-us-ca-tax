import TaxLaw.CheckCorporateCaliforniaRates

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)

inductive Basis where
  | none | chapter2 | chapter3
  deriving Repr, ToJson, FromJson, DecidableEq

structure Cessation where
  ceasedOn : Date
  sourceIncomeAfterCessation : Bool
  alreadyIncludedInTaxMeasure : Bool
  cessationYearNetAfterAdjustmentsCents : Option Int
  deriving Repr, ToJson, FromJson

/-- The status immediately preceding the year is the *income* regime.
    Paying the registration minimum does not make income a Ch. 2 item. -/
structure CaliforniaYear where
  minimum : MinimumYear
  industry : Industry
  lastIncomeRegime : Basis
  californiaSourceIncome : Bool
  currentNet : Option Base
  lastCessation : Option Cessation
  dissolutionOrWithdrawal : Option EnterpriseLaw.Delivered
  deriving Repr, ToJson, FromJson

def taxRecords (x : CaliforniaYear) :=
  annualRecords x.minimum &&
    x.lastCessation.all (fun d => d.ceasedOn.valid && d.ceasedOn.stamp ≤ x.minimum.contact.year.last.stamp) &&
    x.dissolutionOrWithdrawal.all EnterpriseLaw.datesOrdered

def chapterGaps := "Tax period, California contact and filed cessation or withdrawal records"

def ownFranchise (x : CaliforniaYear) :=
  x.minimum.classification == .corporation && doing x.minimum.contact && !shortDormant x.minimum.contact

def OwnFranchise (x : CaliforniaYear) :=
  Business x.minimum.contact ∧ x.minimum.classification = .corporation ∧ ¬Dormant x.minimum.contact

def ownSource (x : CaliforniaYear) :=
  !x.industry.bankUnder23039 && x.californiaSourceIncome && !exceptSource x.minimum.contact &&
   (x.minimum.classification == .corporation || x.minimum.classification == .chapter3AssociationOnly)

def TaxableSource (x : CaliforniaYear) :=
  (x.minimum.classification = .corporation ∨ x.minimum.classification = .chapter3AssociationOnly) ∧
  x.californiaSourceIncome ∧ ¬CoveredByOrder x.minimum.contact (·.noChapter3Source) ∧ ¬BusinessSector x.industry .bank

theorem trade_or_situs (x : CaliforniaYear) :
    (ownFranchise x ↔ OwnFranchise x) ∧ (ownSource x ↔ TaxableSource x) := by
  simp [ownSource, TaxableSource, ownFranchise, OwnFranchise, ← doing_business,
     ← no_business_for_fifteen_days, ← source_order, BusinessSector]
  grind

def newlyActive (x : CaliforniaYear) :=
  x.lastIncomeRegime == .chapter3 && ownFranchise x && !x.industry.bankUnder23039

def TradingAfterSourceOnly (x : CaliforniaYear) :=
  x.lastIncomeRegime = .chapter3 ∧ ¬BusinessSector x.industry .bank ∧ OwnFranchise x

def sourceAfter (x : CaliforniaYear) :=
  x.lastIncomeRegime == .chapter2 && ownSource x && !shortDormant x.minimum.contact &&
    (!ownFranchise x || x.lastCessation.any (fun c =>
      x.minimum.contact.year.contains c.ceasedOn && c.sourceIncomeAfterCessation))

def SourceAfterTrading (x : CaliforniaYear) :=
  x.lastIncomeRegime = .chapter2 ∧ ¬Dormant x.minimum.contact ∧ TaxableSource x ∧
    (¬OwnFranchise x ∨ ∃ c, x.lastCessation = some c ∧
        x.minimum.contact.year.contains c.ceasedOn ∧ c.sourceIncomeAfterCessation)

theorem new_activity (x : CaliforniaYear) : newlyActive x ↔ TradingAfterSourceOnly x := by
  simp [newlyActive, TradingAfterSourceOnly, (trade_or_situs x).1, BusinessSector]
  grind

theorem later_receipts (x : CaliforniaYear) : sourceAfter x ↔ SourceAfterTrading x := by
  simp [sourceAfter, SourceAfterTrading, ← (trade_or_situs x).1, ← (trade_or_situs x).2,
    ← no_business_for_fifteen_days, any_witness]
  grind

/-- The two directions of change each keep the preceding regime in the
    year of change. Charge the new regime in succeeding years. -/
def measuredFranchise (x : CaliforniaYear) :=
  sourceAfter x || (ownFranchise x && !newlyActive x)
def measuredIncome (x : CaliforniaYear) :=
  !measuredFranchise x && (ownSource x || newlyActive x)

def UnderTwo (x : CaliforniaYear) :=
  (OwnFranchise x ∧ ¬TradingAfterSourceOnly x) ∨ SourceAfterTrading x
def UnderThree (x : CaliforniaYear) :=
  TradingAfterSourceOnly x ∨ (TaxableSource x ∧ ¬UnderTwo x)

theorem change_year (x : CaliforniaYear) :
    (measuredFranchise x ↔ UnderTwo x) ∧ (measuredIncome x ↔ UnderThree x) := by
  have both : ¬(SourceAfterTrading x ∧ TradingAfterSourceOnly x) := by
    unfold SourceAfterTrading TradingAfterSourceOnly
    grind
  simp only [←later_receipts, ←new_activity] at both
  simp [measuredIncome, measuredFranchise, UnderThree, UnderTwo, ← later_receipts, ← new_activity,
    ← (trade_or_situs x).1, ← (trade_or_situs x).2]
  grind

theorem only_one_income_tax (x : CaliforniaYear) : ¬ (UnderTwo x ∧ UnderThree x) := by
  rw [← (change_year x).1, ← (change_year x).2]
  simp [measuredIncome]
  grind

structure Transition where
  entireChangeYear : Basis
  afterChange : Basis
  firstSubsequentYearIsCommencement23151_1Or23183_1 : Bool
  deriving Repr, ToJson, DecidableEq

inductive Direction where
  | commence | discontinue
  deriving DecidableEq

def planChange (s : Direction) (x : CaliforniaYear) :=
  requireFacts (taxRecords x) chapterGaps <| match s with
    | .commence => assess (newlyActive x) false (Transition.mk .chapter3 .chapter2 true)
    | .discontinue => assess (sourceAfter x) false (Transition.mk .chapter2 .chapter3 false)

def AfterChange (s : Direction) (t : Transition) : Prop :=
  match s with
  | .commence => t.entireChangeYear = .chapter3 ∧ t.afterChange = .chapter2 ∧
       t.firstSubsequentYearIsCommencement23151_1Or23183_1
  | .discontinue => t.entireChangeYear = .chapter2 ∧ t.afterChange = .chapter3 ∧
       ¬t.firstSubsequentYearIsCommencement23151_1Or23183_1

def LawChange (s : Direction) (x : CaliforniaYear) (y : Outcome Transition) :=
  Supported (taxRecords x) chapterGaps
    (Determination (if s = .commence then TradingAfterSourceOnly x else SourceAfterTrading x)
      False (AfterChange s) y) y

theorem transition_rule (s : Direction) (x : CaliforniaYear) (y : Outcome Transition) :
    planChange s x = y ↔ LawChange s x y := by
  have a (r : Transition) : Transition.mk .chapter3 .chapter2 true = r ↔ AfterChange .commence r := by
    cases r; simp [AfterChange]; grind
  have b (r : Transition) : Transition.mk .chapter2 .chapter3 false = r ↔ AfterChange .discontinue r := by
    cases r; simp [AfterChange]; grind
  cases s with
  | commence => exact supported Iff.rfl (determines (new_activity x) (by simp) a y)
  | discontinue => exact supported Iff.rfl (determines (later_receipts x) (by simp) b y)

def activeCalifornia (i : Industry) : CaliforniaYear :=
  ⟨januaryAfter 16,i,.chapter2,true,some ⟨0,10000000,[.additionalBusiness]⟩,none,none⟩

def fromOutside : CaliforniaYear :=
  let y := activeCalifornia nonfinancial
  let c : Contacts := ⟨calendar,⟨false,false,false,true,[]⟩,none,none,none⟩
  {y with
    minimum := {y.minimum with enrollments := [], contact := c}
    lastIncomeRegime := .chapter3
    currentNet := some ⟨0,100000,[]⟩}

def switchYear (s : Direction) : CaliforniaYear :=
  match s with
  | .commence =>
    let m := fromOutside.minimum
    let c := {m.contact with nexus := {m.contact.nexus with activeCAForPecuniaryGain := true}}
    {fromOutside with minimum := {m with contact := c}}
  | .discontinue => {fromOutside with lastIncomeRegime := .chapter2}

def changeRule (s : Direction) : Rule :=
  rule (LawChange s) (planChange s) (transition_rule s) (switchYear s)

theorem source_before_and_after_the_switch :
    measuredIncome (switchYear .commence) ∧ measuredFranchise (switchYear .discontinue) ∧
    measuredIncome fromOutside := by decide +kernel

end TaxLaw.CheckCorporate
