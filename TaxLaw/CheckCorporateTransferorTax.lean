import TaxLaw.CheckCorporateTransferDay

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace Acquisition
open California (Date)

structure Acquired where
  assetsUnder332or361 : Option Reorg.Succession
  distributorOrTransferorYear : Dates
  dates : TransferTimes
  recordsToClose : Option CaliforniaYear
  deriving Repr, ToJson, FromJson

def covered (x : Acquired) :=
  x.assetsUnder332or361.any (fun a => Reorg.succeeds a && !Reorg.formOnly a)

def ChangingYear (x : Acquired) :=
  ∃ a, x.assetsUnder332or361 = some a ∧ CompanyGroupLaw.coveredAssets a ∧ ¬Reorg.formOnly a

theorem covered_nonF (x : Acquired) : covered x ↔ ChangingYear x := by
  simp [covered, ChangingYear, any_witness, CompanyGroupLaw.qualifying_transfers]

def chapterTax (a : CaliforniaYear) :=
  measuredFranchise a || coveredExit a || (exposed a.minimum && !shortDormant a.minimum.contact)

def Chapter2 (a : CaliforniaYear) :=
  Dissolution a ∨ UnderTwo a ∨ (Exposure a.minimum ∧ ¬Dormant a.minimum.contact)

theorem short_franchise (a : CaliforniaYear) : chapterTax a ↔ Chapter2 a := by
  simp [chapterTax,Chapter2,(change_year a).1,exit_charge,state_link,←no_business_for_fifteen_days]
  grind

inductive AssessmentBasis where
  | general23151_1 | bankOrFinancial23181
  deriving Repr, ToJson, DecidableEq

inductive CloseResult where
  | atScheduledClose (date : Date)
  | earlyNoChapter2Liability (through : Date)
  | shortTax (through : Date) (sectionOfChapter : AssessmentBasis) (charge : Charge)
  deriving Repr, ToJson, DecidableEq

def mandate (i : Industry) :=
  if sector i == .corporation then AssessmentBasis.general23151_1 else .bankOrFinancial23181

def ShortBasis (i : Industry) : AssessmentBasis → Prop
  | .general23151_1 => BusinessSector i .corporation
  | .bankOrFinancial23181 => BusinessSector i .bank ∨ BusinessSector i .financial

theorem directed_computation (i : Industry) (s : AssessmentBasis) : mandate i = s ↔ ShortBasis i s := by
  cases s <;> simp [mandate, ShortBasis, ←leasing_exception] <;> cases sector i <;> simp

/-- Every Chapter 2 branch uses the same measure and the industry
    rate. Only the income-tax levy selects Chapter 3. -/
def shortened (x : Acquired) (d : Date) (a : CaliforniaYear) : Option CloseResult :=
  if !taxRecords a || a.minimum.contact.year != ⟨x.distributorOrTransferorYear.first,d⟩ then none
  else if !chapterTax a then some (.earlyNoChapter2Liability d)
  else (amount a .ordinary).map (.shortTax d (mandate a.industry))

def ShortTax (x : Acquired) (d : Date) (a : CaliforniaYear) (v : CloseResult) :=
  a.minimum.contact.year = ⟨x.distributorOrTransferorYear.first,d⟩ ∧ taxRecords a ∧
    ((¬ Chapter2 a ∧ v = .earlyNoChapter2Liability d) ∨
     (Chapter2 a ∧ ∃ s c, ShortBasis a.industry s ∧ TaxDue a .ordinary c ∧ v = .shortTax d s c))

theorem short_result (x : Acquired) (d : Date) (a : CaliforniaYear) (v : CloseResult) :
    shortened x d a = some v ↔ ShortTax x d a v := by
  cases t:chapterTax a <;>
    simp [shortened,ShortTax,Option.map_eq_some_iff,← short_franchise,t, ←charged_amount,
          ←directed_computation] <;> grind

def completed (x : Acquired) (d : Date) :=
  if !x.distributorOrTransferorYear.ordered || !x.distributorOrTransferorYear.contains d then none
  else if d == x.distributorOrTransferorYear.last then some (CloseResult.atScheduledClose d)
  else x.recordsToClose.bind (shortened x d)

def YearEnds (x : Acquired) (v : CloseResult) :=
  ∃ d, ClosingDate x.dates d ∧ x.distributorOrTransferorYear.ordered ∧
    x.distributorOrTransferorYear.contains d ∧
    ((d = x.distributorOrTransferorYear.last ∧ v = .atScheduledClose d) ∨
     (d ≠ x.distributorOrTransferorYear.last ∧
       ∃ a, x.recordsToClose = some a ∧ ShortTax x d a v))

theorem short_or_normal (x : Acquired) (v : CloseResult) :
    (deemedDay x.dates).bind (completed x) = some v ↔ YearEnds x v := by
  simp only [YearEnds, Option.bind_eq_some_iff, closing_on_holiday]
  apply exists_congr
  intro d
  by_cases last : d = x.distributorOrTransferorYear.last <;>
    simp [completed,last,Option.bind_eq_some_iff,short_result] <;> grind

def periodGaps := "核定全数移转与提前选日、节假日、转让人原纳税期，按确定的短期提供州内业务及所得"

def closeYear (x : Acquired) : Outcome CloseResult :=
  if covered x then finding periodGaps ((deemedDay x.dates).bind (completed x)) else .outside

def ShortBy381b (x : Acquired) (y : Outcome CloseResult) :=
  (¬ChangingYear x ∧ y = .outside) ∨ (ChangingYear x ∧ Finding periodGaps (YearEnds x) y)

theorem transferor_year (x : Acquired) (y : Outcome CloseResult) :
    closeYear x = y ↔ ShortBy381b x y := by
  simp [closeYear,ShortBy381b,←covered_nonF,←found (short_or_normal x)]
  grind

def crossingYear (i : Industry) : Acquired :=
  let p := activeCalifornia i
  let c := {p.minimum.contact with year := ⟨calendar.first,saturday.acquirerYearEnd⟩}
  let y := {p with minimum := {p.minimum with contact := c}}
  ⟨some (.transfer361 .controlledD true true),calendar,saturday,some y⟩

def finalYear := rule ShortBy381b closeYear transferor_year (crossingYear financial)

theorem form_only_and_missing_distribution :
    closeYear {(crossingYear bank) with assetsUnder332or361 := some (.transfer361 .changeF true true)} =
      .outside ∧
    closeYear {(crossingYear bank) with assetsUnder332or361 := some (.transfer361 .courtG true false)} =
      .outside ∧
    closeYear (crossingYear financial) = .ordinary (.shortTax ⟨2025,11,30⟩ .bankOrFinancial23181
       ⟨.current,.chapter2,⟨1084,10000000,800,10840000000,10840000000⟩⟩) := by decide +kernel
end Acquisition
end TaxLaw.CheckCorporate
