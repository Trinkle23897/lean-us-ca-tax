import TaxLaw.WhichCreditCeiling
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (era exceptions)
inductive Treatment where
 | tax | toQualifiedSales6902_5 | soldEligiblePart | electedFilmRegular | electedFilmAnnual | annualRefund
 deriving Repr,DecidableEq,ToJson,FromJson
structure Item where
  start : Nat
  sectionNumber : String
  designatedChapterIncludingFormerCarry : Bool
  how : Treatment
  deriving Repr,ToJson,FromJson

/-- Each entry is an otherwise valid portion. The two film credit
    elections have different scopes. Classify the seller's assigned
    portion independently from the assignee's use. -/
def forResale := ["17053.95","17053.98","17053.98.1","23695","23698","23698.1"]
def film4 := ["17053.98.1","23698.1"]
def filmForSales := ["17053.85","23685"] ++ forResale
def validUse (corp : Bool) (i : Item) :=
 let s := i.sectionNumber
 match i.how with
 | .tax => !(s == "17052.11" && i.start < 2026)
 | .toQualifiedSales6902_5 =>
   i.start ≥ 2020 && filmForSales.contains s && (!film4.contains s || i.start ≥ 2024)
 | .soldEligiblePart => forResale.contains s && i.start ≥ 2027
 | .electedFilmRegular | .electedFilmAnnual =>
   i.start ≥ 2025 && s == (if corp then "23698.1" else "17053.98.1")
 | .annualRefund => i.start ≥ 2027 && s == (if corp then "23036.5" else "17039.5")
def carveOut (i : Item) :=
 i.how == .toQualifiedSales6902_5 || (i.start ≥ 2027 && i.how != .tax)
def listedOther (corp : Bool) (i : Item) :=
 (exceptions corp (era i.start)).contains i.sectionNumber
inductive CapClass where
 | outside | chargeable | beforeBusiness | afterBusiness
 deriving Repr,DecidableEq,ToJson

def classify (k : CapVersion) (corp : Bool) (i : Item) : Option CapClass :=
 if !governs k i.start || !validUse corp i then none
 else if carveOut i || !i.designatedChapterIncludingFormerCarry then some .outside
 else if !listedOther corp i then some .chargeable
 else if corp then some .outside
 else if k == .half then some .beforeBusiness
 else some .afterBusiness
theorem exceptions_order (k : CapVersion) (corp : Bool) (i : Item) (v : CapClass) :
    classify k corp i = some v ↔ governs k i.start ∧ validUse corp i ∧
    ((carveOut i ∨ ¬i.designatedChapterIncludingFormerCarry ∨
      (corp ∧ listedOther corp i)) ∧ v=.outside ∨
    (¬carveOut i ∧ i.designatedChapterIncludingFormerCarry ∧
      ((¬listedOther corp i ∧ v=.chargeable) ∨
       (listedOther corp i ∧ ¬corp ∧
          ((k=.half ∧ v=.beforeBusiness) ∨ (k≠.half ∧ v=.afterBusiness)))))) := by
  unfold classify; grind
theorem true_group_limit (k : CapVersion) (corp : Bool) (i : Item) :
    classify k corp i = some .chargeable ↔
    governs k i.start ∧ validUse corp i ∧ i.designatedChapterIncludingFormerCarry ∧
     ¬listedOther corp i ∧ ¬carveOut i := by
  rw [exceptions_order];grind
end TaxLaw.ConstructionLaw
