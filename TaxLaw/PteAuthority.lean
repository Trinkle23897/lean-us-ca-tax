import TaxLaw.PtePeriods
namespace TaxLaw.PteLedger
open Lean
open Quoted
open AccountingYear (Interval)
open California (Date)

-- §19907 supplies a default specified date for the old part. Both
-- parts expressly fix the §7704 test and retain the §17008.5 changes.
def ptpDate (t : Conform.Test) := Conform.specified {t with specific := .enactedThrough ⟨2021,1,1⟩}
theorem dated_reference (t : Conform.Test) (ordinary : t.specific = .ordinary)
    (y : t.yearBegins.year = 2025) :
    Conform.specified t = some ⟨2025,1,1⟩ ∧ ptpDate t = some ⟨2021,1,1⟩ := by
  simp [Conform.specified,ordinary,y,California.Construction.specifiedDate,ptpDate,Date.valid]

def addForOtherState (newer : Bool) (year paidNet used : Nat) :=
  if (if newer then 2026 ≤ year else 2022 ≤ year && year ≤ 2026) then paidNet+used else paidNet

-- Conditional on an actual credit reducing net tax, for §§18001/2.
theorem other_state_base (old new net year : Nat) (start : 2022 ≤ year) (stop : year ≤ 2026)
    (beforeNew : year < 2026 → new = 0) :
    addForOtherState true year (addForOtherState false year net old) new = net+old+new := by
  simp [addForOtherState,start,stop]
  grind

def oldAmendments (year : Nat) :=
  (2021 ≤ year && year ≤ 2025,2021 ≤ year && year ≤ 2026,year == 2026)

theorem old_amendment_terms (y : Nat) :
    let m := oldAmendments y
    (m.1 ↔ 2021 ≤ y ∧ y ≤ 2025) ∧ (m.2.1 ↔ 2021 ≤ y ∧ y ≤ 2026) ∧
      (m.2.2 ↔ y = 2026) := by simp [oldAmendments]

structure Administration where
  unalteredReturnParts : List String
  collectionPart : String
  defaultDefinitionsUnlessContextRequiresOtherwise : List String
  bindEachMemberIrrevocablyForYear : Bool
  amountWithOtherTaxOrFee : Nat
  deriving Repr,ToJson

def parts := ["10","10.2","11"]
def administration (newer contextDiffers : Bool) (r : StateOwner.Computation) (other : Nat) :=
  Administration.mk parts "10.2"
    (if contextDiffers then [] else (if newer then "10.4.1" else "10.4")::parts)
    r.bindingElection (other+r.additionalTax)

theorem retain_liabilities (r : StateOwner.Computation) (other : Nat) (c n : Bool) :
    let a := administration n c r other
    a.unalteredReturnParts = ["10","10.2","11"] ∧ a.collectionPart = "10.2" ∧
    (a.defaultDefinitionsUnlessContextRequiresOtherwise = [] ↔ c) ∧
    (a.bindEachMemberIrrevocablyForYear ↔ r.bindingElection) ∧
    a.amountWithOtherTaxOrFee - other = r.additionalTax := by
  simp [administration,parts]

-- Permission to issue a regulation. An actual rule, guideline or
-- procedure prescribed pursuant to the relevant part or credit
-- provision need not be a regulation to receive the APA exclusion.
def ftbRules (necessary appropriate instrumentPrescribedUnderPartOrCredit : Bool) :=
  (necessary || appropriate,instrumentPrescribedUnderPartOrCredit)

theorem authorized (n a f : Bool) :
    (ftbRules n a f).1 = true ↔ n ∨ a := by simp [ftbRules]
theorem apa_limited (n a f : Bool) :
    (ftbRules n a f).2 = true ↔ f := Iff.rfl

-- Older credit §41 expansion exception and nonmonetary finding.
def olderExpansion (underF : Bool) :=
  (underF,"Provide tax relief to small businesses facing COVID-19 economic hardship.")
theorem reporting_scope (underF : Bool) : (olderExpansion underF).1 ↔ underF := Iff.rfl
end TaxLaw.PteLedger
