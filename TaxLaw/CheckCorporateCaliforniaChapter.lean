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

/-- The prior assessment can lag a change of business status by one year.
    Payment of a registration minimum alone is not a Ch. 2 income assessment. -/
structure CaliforniaYear where
  minimum : MinimumYear
  industry : Industry
  lastIncomeRegime : Basis
  lastBusinessBeganOn : Option Date
  californiaSourceIncome : Bool
  currentNet : Option Base
  lastCessation : Option Cessation
  dissolutionOrWithdrawal : Option EnterpriseLaw.Delivered
  deriving Repr, ToJson, FromJson

def ownFranchise (x : CaliforniaYear) :=
  x.minimum.classification == .corporation && doing x.minimum.contact && !shortDormant x.minimum.contact

def OwnFranchise (x : CaliforniaYear) :=
  Business x.minimum.contact ∧ x.minimum.classification = .corporation ∧ ¬Dormant x.minimum.contact

def ownSource (x : CaliforniaYear) :=
  !x.industry.bankUnder23039 && x.californiaSourceIncome && !exceptSource x.minimum.contact &&
   (x.minimum.classification == .corporation || x.minimum.classification == .chapter3AssociationOnly)

def TaxableSource (x : CaliforniaYear) :=
  (x.minimum.classification = .corporation ∨ x.minimum.classification = .chapter3AssociationOnly) ∧
  x.californiaSourceIncome ∧ ¬CoveredByOrder x.minimum.contact true ∧ ¬BusinessSector x.industry .bank

theorem trade_or_situs (x : CaliforniaYear) :
    (ownFranchise x ↔ OwnFranchise x) ∧ (ownSource x ↔ TaxableSource x) := by
  simp [ownSource, TaxableSource, ownFranchise, OwnFranchise, ← doing_business,
     ← no_business_for_fifteen_days, ← source_order, BusinessSector]
  grind

def taxRecords (x : CaliforniaYear) :=
  annualRecords x.minimum &&
    x.lastBusinessBeganOn.all (fun t => t.valid && t.stamp ≤ x.minimum.contact.year.last.stamp) &&
    (x.lastIncomeRegime != .chapter3 || !ownFranchise x || x.lastBusinessBeganOn.isSome) &&
    (x.lastIncomeRegime != .chapter2 || !ownSource x || ownFranchise x || x.lastCessation.isSome) &&
    x.lastCessation.all (fun d => d.ceasedOn.valid && d.ceasedOn.stamp ≤ x.minimum.contact.year.last.stamp) &&
    x.lastBusinessBeganOn.all (fun b => b.stamp ≥ x.minimum.contact.year.first.stamp ||
      x.lastCessation.all (fun c => c.ceasedOn != b)) &&
    x.dissolutionOrWithdrawal.all EnterpriseLaw.datesOrdered

def chapterGaps := "Tax period, California contact and chronological order of commencement, cessation or withdrawal"

def beforeOpening (x : CaliforniaYear) (date : Option Date) : Nat :=
  (date.filter (fun d => d.stamp < x.minimum.contact.year.first.stamp) |>.map Date.stamp).getD 0

def beganBefore (x : CaliforniaYear) := beforeOpening x x.lastBusinessBeganOn
def stoppedBefore (x : CaliforniaYear) := beforeOpening x (x.lastCessation.map Cessation.ceasedOn)

/-- Resolve the opening status after any transition taxed under the departing
    regime. A former trading company without continuing source income can
    leave both income regimes. An earlier cessation predating a restart
    does not turn a continuing business into a former business. -/
def openingBasis (x : CaliforniaYear) :=
  if x.lastIncomeRegime == .chapter3 && stoppedBefore x < beganBefore x then Basis.chapter2
  else if x.lastIncomeRegime == .chapter2 && beganBefore x < stoppedBefore x then
    if x.lastCessation.any (·.sourceIncomeAfterCessation) then .chapter3 else .none
  else x.lastIncomeRegime

def Entering (x : CaliforniaYear) (b : Basis) :=
  let afterBeginning := x.lastIncomeRegime = .chapter3 ∧ beganBefore x > stoppedBefore x
  let afterEnding := x.lastIncomeRegime = .chapter2 ∧ stoppedBefore x > beganBefore x
  let retainedSource := ∃ d, x.lastCessation = some d ∧ d.sourceIncomeAfterCessation
  (afterBeginning ∧ b = .chapter2) ∨
  (afterEnding ∧ ((retainedSource ∧ b = .chapter3) ∨ (¬retainedSource ∧ b = .none))) ∨
  (¬afterBeginning ∧ ¬afterEnding ∧ b = x.lastIncomeRegime)

theorem once_per_change (x : CaliforniaYear) (b : Basis) :
    openingBasis x = b ↔ Entering x b := by
  cases h : x.lastCessation <;> simp [openingBasis,Entering,h] <;> grind

def newlyActive (x : CaliforniaYear) :=
  openingBasis x == .chapter3 && ownFranchise x && !x.industry.bankUnder23039

def TradingAfterSourceOnly (x : CaliforniaYear) :=
  Entering x .chapter3 ∧ ¬BusinessSector x.industry .bank ∧ OwnFranchise x

def sourceAfter (x : CaliforniaYear) :=
  openingBasis x == .chapter2 && ownSource x && !shortDormant x.minimum.contact &&
    (!ownFranchise x || x.lastCessation.any (fun c =>
      x.minimum.contact.year.contains c.ceasedOn && c.sourceIncomeAfterCessation))

def SourceAfterTrading (x : CaliforniaYear) :=
  Entering x .chapter2 ∧ ¬Dormant x.minimum.contact ∧ TaxableSource x ∧
    (¬OwnFranchise x ∨ ∃ c, x.lastCessation = some c ∧
        x.minimum.contact.year.contains c.ceasedOn ∧ c.sourceIncomeAfterCessation)

theorem new_activity (x : CaliforniaYear) : newlyActive x ↔ TradingAfterSourceOnly x := by
  simp [newlyActive, TradingAfterSourceOnly, ←once_per_change, (trade_or_situs x).1, BusinessSector]
  grind

theorem later_receipts (x : CaliforniaYear) : sourceAfter x ↔ SourceAfterTrading x := by
  simp [sourceAfter, SourceAfterTrading, ←once_per_change, ← (trade_or_situs x).1, ← (trade_or_situs x).2,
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
    simp only [SourceAfterTrading,TradingAfterSourceOnly,←once_per_change]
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
  thisAssessmentYear : Basis
  thisYearIsDeemedCommencement : Bool
  deriving Repr, ToJson, DecidableEq

inductive Direction where
  | commence | discontinue
  deriving DecidableEq

def isChange (s : Direction) (x : CaliforniaYear) :=
  if s == .commence then newlyActive x else sourceAfter x

def Changed (s : Direction) (x : CaliforniaYear) :=
  if s = .commence then TradingAfterSourceOnly x else SourceAfterTrading x

def subsequent (s : Direction) (x : CaliforniaYear) : Bool :=
  match s with
  | .commence => x.lastIncomeRegime == .chapter3 && openingBasis x == .chapter2
  | .discontinue => stoppedBefore x > beganBefore x && !ownFranchise x && ownSource x

def Subsequent (s : Direction) (x : CaliforniaYear) : Prop :=
  match s with
  | .commence => Entering x .chapter2 ∧ x.lastIncomeRegime = .chapter3
  | .discontinue => TaxableSource x ∧ ¬OwnFranchise x ∧ beganBefore x < stoppedBefore x

def transition (s : Direction) (after : Bool) : Transition :=
  match s with
  | .commence => ⟨.chapter3,.chapter2,true,if after then .chapter2 else .chapter3,after⟩
  | .discontinue => ⟨.chapter2,.chapter3,false,if after then .chapter3 else .chapter2,false⟩

def AfterChange (s : Direction) (after : Bool) (t : Transition) : Prop :=
  (t.firstSubsequentYearIsCommencement23151_1Or23183_1 ↔ s = .commence) ∧
  (t.thisYearIsDeemedCommencement ↔ s = .commence ∧ after) ∧
  (after → t.thisAssessmentYear = t.afterChange) ∧ (¬after → t.thisAssessmentYear = t.entireChangeYear) ∧
  match s with
  | .commence => t.entireChangeYear = .chapter3 ∧ t.afterChange = .chapter2
  | .discontinue => t.entireChangeYear = .chapter2 ∧ t.afterChange = .chapter3

theorem date_of_commencement (s : Direction) (later : Bool) (v : Transition) :
    transition s later = v ↔ AfterChange s later v := by
  cases v; cases later <;> cases s <;> simp [transition,AfterChange] <;> grind

def planChange (s : Direction) (x : CaliforniaYear) :=
  requireFacts (taxRecords x) chapterGaps <|
    if isChange s x then .ordinary (transition s false)
    else if subsequent s x then .special (transition s true) else .outside

def LawChange (s : Direction) (x : CaliforniaYear) (y : Outcome Transition) :=
  Supported (taxRecords x) chapterGaps
    ((Changed s x ∧ ∃ t, y = .ordinary t ∧ AfterChange s false t) ∨
    (¬Changed s x ∧ Subsequent s x ∧ ∃ t, y = .special t ∧ AfterChange s true t) ∨
    (¬Changed s x ∧ ¬Subsequent s x ∧ y = .outside)) y

theorem transition_rule (s : Direction) (x : CaliforniaYear) (y : Outcome Transition) :
    planChange s x = y ↔ LawChange s x y := by
  have a : isChange s x ↔ Changed s x := by cases s <;> simp [isChange,Changed,new_activity,later_receipts]
  have b : subsequent s x ↔ Subsequent s x := by
    cases s <;> simp [subsequent,Subsequent,←once_per_change,←(trade_or_situs x).1,←(trade_or_situs x).2] <;> grind
  simp [planChange,LawChange,Supported,requireFacts,←a,←b,←date_of_commencement]
  grind

def activeCalifornia (i : Industry) : CaliforniaYear :=
  ⟨januaryAfter 16,i,.chapter2,none,true,some ⟨0,10000000,[.additionalBusiness]⟩,none,none⟩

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
    {fromOutside with minimum := {m with contact := c}, lastBusinessBeganOn := some ⟨2025,6,1⟩}
  | .discontinue => {fromOutside with lastIncomeRegime := .chapter2, lastCessation := some ⟨calendar.first,true,true,none⟩}

def changeRule (s : Direction) : Rule :=
  rule (LawChange s) (planChange s) (transition_rule s) (switchYear s)

theorem source_before_and_after_the_switch :
    measuredIncome (switchYear .commence) ∧ measuredFranchise (switchYear .discontinue) ∧
    measuredIncome fromOutside := by decide +kernel

def startedLastPeriod : CaliforniaYear :=
  {(switchYear .commence) with lastBusinessBeganOn := some ⟨2024,12,18⟩}
def ceasedLastPeriod : CaliforniaYear :=
  {(switchYear .discontinue) with lastCessation := some ⟨⟨2024,12,19⟩,true,true,none⟩}

theorem both_transitions_end_after_one_year :
    planChange .commence startedLastPeriod = .special ⟨.chapter3,.chapter2,true,.chapter2,true⟩ ∧
    measuredFranchise startedLastPeriod ∧ ¬measuredIncome startedLastPeriod ∧
    planChange .discontinue ceasedLastPeriod = .special ⟨.chapter2,.chapter3,false,.chapter3,false⟩ ∧
    measuredIncome ceasedLastPeriod ∧ ¬measuredFranchise ceasedLastPeriod := by decide +kernel

theorem same_day_order_is_missing :
    planChange .discontinue {ceasedLastPeriod with lastBusinessBeganOn := some ⟨2024,12,19⟩} =
      .needs chapterGaps := by decide +kernel

end TaxLaw.CheckCorporate
