import TaxLaw.BaseYear
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open BaseYear
deriving instance FromJson, ToJson for Event
deriving instance Repr, ToJson for Entry, Authority, Remedy
deriving instance FromJson, ToJson for Defect
deriving instance Repr, FromJson, ToJson for Restricted, Crop
deriving instance Repr, ToJson, DecidableEq for Method

-- The at-lien snapshot belongs to the new assessment year. A dated
-- completion on that day must be verified to be after the snapshot.
structure RollFacts where
  event : Event
  atDate : Date
  reachedLienWhenSameDay : Bool
  taxable : Bool
  appraisalOfChangedPartCents : Nat
  baseOfRemainderCents : Nat
  deriving Repr, ToJson, FromJson

def changeAt (x : RollFacts) : Change :=
  let first := x.atDate.year * 10000 + 101
  let next := if x.atDate.stamp == first && !x.reachedLienWhenSameDay then first else first+10000
  ⟨true, x.event, x.atDate.stamp, next, x.appraisalOfChangedPartCents, x.baseOfRemainderCents⟩

def rollEntry (k : String) (x : RollFacts) : Option (Resolution (Option Entry)) := do
  guard (k=="50" || k=="71")
  guard (x.atDate.valid && x.atDate.year≥1997)
  let y := changeAt x
  guard (!temporary y || (x.atDate.month==1 && x.atDate.day==1 && x.reachedLienWhenSameDay))
  return ⟨x.taxable && (k=="50" || x.event != .purchaseOrChange),
      temporary y, none, some (established y), some (inProgress y)⟩

def projectPhase (done : Bool) : RollFacts :=
  if done then ⟨.completion,⟨2025,2,18⟩,true,true,9000000,40000000⟩
  else ⟨.progressAtLien,⟨2025,1,1⟩,true,true,5000000,40000000⟩

theorem two_rolls_of_one_project :
    resolve (rollEntry "50") (projectPhase false)=
       some (some ⟨20250101,5000000,none,40000000,true⟩) ∧
    resolve (rollEntry "71") (projectPhase true)=
       some (some ⟨20260101,9000000,some 9000000,40000000,false⟩) := by decide +kernel

structure Correction where
  under110point1a2 : Bool
  defect : Defect
  establishedYear : Nat
  discovered : Date
  placedOnCurrentOrPreparedRollOrCorrected : Date
  preponderance : Bool
  clearConvincingIncludingOfficePapers : Bool
  originalCents : Nat
  correctedCents : Nat
  deriving Repr, FromJson, ToJson

def correctionFacts (x : Correction) : Review :=
  ⟨x.under110point1a2,x.defect,x.establishedYear,x.discovered.year,
   x.placedOnCurrentOrPreparedRollOrCorrected.stamp,x.preponderance,
   x.clearConvincingIncludingOfficePapers,x.originalCents,x.correctedCents⟩

inductive ValuationIssue where
  | error (x : Correction)
  | enforceable (special : Option Restricted)
  | planting (v : Crop)
  deriving Repr, ToJson, FromJson

inductive BaseResult where
  | outside
  | correction (action : Authority) (ifMade : Remedy)
  | specialMethod (use : Method)
  | cropBaseCents (amount : Nat)
  deriving Repr, ToJson, DecidableEq

def initialValue : String → ValuationIssue → Option (Resolution BaseResult)
  | "51.5", .error x => do
    guard (x.discovered.valid && x.placedOnCurrentOrPreparedRollOrCorrected.valid &&
           1997≤x.establishedYear && x.establishedYear≤x.discovered.year &&
           x.discovered.stamp≤x.placedOnCurrentOrPreparedRollOrCorrected.stamp)
    let y := correctionFacts x
    return ⟨x.under110point1a2, power y == .tooLate, .outside,
       .correction (power y) (remedyIfCorrected y), .correction .tooLate .none⟩
  | "52", .enforceable s =>
      some (.onlyWhen s.isSome .outside ((s.map (.specialMethod ∘ exceptionMethod)).getD .outside))
  | "53", .planting v => do
    guard (!v.greaterDensity || v.extraNonEquivalentFullCash ≤ v.firstTaxableLienFullCash)
    return ⟨v.fruitNutOrVineExemptXIII3i,replacements v,.outside,
            .cropBaseCents v.firstTaxableLienFullCash, .cropBaseCents (replaced v)⟩
  | _,_ => none

def clerical (day : Nat) (proof : Bool) : ValuationIssue :=
 .error ⟨true,.mechanicalWithoutJudgment true,2021,⟨2025,5,3⟩,⟨2025,7,day⟩,true,proof,52000000,41000000⟩

def newVines (age : Nat) : ValuationIssue :=
 .planting ⟨true,true,age,true,true,true,true,6000000,2800000,800000⟩

theorem evidence_changes_after_july :
    resolve (initialValue "51.5") (clerical 1 false)=some (.correction (.requiredIn 2025) .cancellationOrRefund) ∧
    resolve (initialValue "51.5") (clerical 2 false)=some (.correction .evidenceMissing .none) ∧
    resolve (initialValue "51.5") (clerical 2 true)=some (.correction (.requiredIn 2025) .cancellationOrRefund) :=
    by decide +kernel

theorem denser_orchard :
    resolve (initialValue "53") (newVines 14)=some (.cropBaseCents 3600000) ∧
    resolve (initialValue "53") (newVines 15)=some (.cropBaseCents 6000000) := by decide +kernel

theorem enter_changed_part (k : String) (x : RollFacts) (v : (Option BaseYear.Entry)) :
    resolve (rollEntry k) x=some v ↔ permits (rollEntry k) x v :=
  prescribed_effect (rollEntry k) x v

theorem base_permitted (k : String) (x : ValuationIssue) (v : BaseResult) :
    resolve (initialValue k) x=some v ↔ permits (initialValue k) x v :=
  prescribed_effect (initialValue k) x v
end TaxLaw.RealEstateLaw
