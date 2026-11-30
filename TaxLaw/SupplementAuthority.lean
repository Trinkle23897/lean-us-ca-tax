import TaxLaw.SupplementScope
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Supp (Subject Construction EventValue)
deriving instance Repr, ToJson, FromJson for EventValue

inductive SupplementalTest where
  | scope (x : Subject)
  | liabilities (other special : Int) (displaced : Bool)
  | period (event : Date)
  | rate (ordinary excessEligible : Nat)
  | value (whenOccurred : Date) (amount : EventValue)
  | taxable (factored fullCash : Nat) (priorStateAllocation : Option Nat)
  | fixture (moved : Date) (coveredSeparateAddOrRemoval : Bool)
  | builder (facts : Construction)
  deriving Repr, ToJson, FromJson

inductive SupplementalEffect where
  | outside
  | authorizedOnlyHere (onRoll : Bool)
  | additionalWithDivisionAndDefinitions (net : Int)
  | rollFor (fiscalYear : Nat)
  | ratePPM (value : Nat)
  | includedKind (included : Bool)
  | taxYear (fromDate throughDate : Date)
  | fullOnEvent (whenOccurred : Date) (value : Nat)
  | carries (value : Nat)
  | noEscape4837point5
  | annualReportAndOneProratedBill (applicable : Bool)
  | builderStatus (completion mandatoryNoticeBy : Option Date)
        (penalty482IfNoticeMissed : Bool)
  deriving Repr, ToJson, DecidableEq

def supplementalTerms : String → SupplementalTest → Option (Resolution SupplementalEffect)
  | k, .scope x => do
      let yes := Supp.place x
      match k with
      | "75" | "75.7" | "75.14" => return .onlyWhen yes (.authorizedOnlyHere false) (.authorizedOnlyHere true)
      | "75.5" => return .onlyWhen (Supp.propertyIn x.property) (.includedKind false) (.includedKind true)
      | "75.13" => return .onlyWhen yes .outside .noEscape4837point5
      | _ => none
  | "75.1", .liabilities other new displaced =>
      some ⟨true,displaced,.outside,.additionalWithDivisionAndDefinitions (other+new),.outside⟩
  | k, .period d => do
      guard (d.valid && d.year≥1983)
      let y := Supp.fiscal d
      let result ← match k with
          | "75.2" => some (SupplementalEffect.rollFor y)
          | "75.3" => some (SupplementalEffect.rollFor (y+1))
          | "75.6" => some (SupplementalEffect.taxYear ⟨y,7,1⟩ ⟨y+1,6,30⟩)
          | _ => none
      return .onlyWhen true .outside result
  | "75.4", .rate base excess => some (.onlyWhen true .outside (.ratePPM (Supp.rate base excess)))
  | k, .value d x => do
      guard (d.valid && (k=="75.8" || k=="75.10"))
      let normal := match x with
        | .changedInterest cash _ => cash
        | _ => Supp.appraise x
      let override := match x with
        | .changedInterest _ (some _) | .removal _ => true
        | _ => false
      return ⟨Supp.fiscal d≥1983,override,.outside,.fullOnEvent d normal,
               .fullOnEvent d (Supp.appraise x)⟩
  | "75.9", .taxable factored market state =>
      some ⟨true,state.isSome,.outside,.carries (min factored market),
                                  .carries (Supp.taxable factored market state)⟩
  | "75.15", .fixture d independent => do
      guard d.valid
      -- 1987 Stats. ch. 261, AB 297. BOE Letter to Assessors 87/58.
      return .onlyWhen (independent && d.stamp≥19870301 && d.stamp<19870801)
            (.annualReportAndOneProratedBill false) (.annualReportAndOneProratedBill true)
  | "75.12", .builder b => do
      guard (b.functionallyAvailable.valid && b.firstNonIncidentalUseOrLease.all Date.valid &&
                    b.firstUnrecordedOwnershipSale.all Date.valid)
      let last := Supp.reportBy b
      return .onlyWhen true .outside (.builderStatus (Supp.completion b) last last.isSome)
  | _,_ => none

def publicMonth (cash : Nat) : SupplementalTest :=
  .scope ⟨true,.newPublicMonthToMonth cash,true,true⟩

def builderRent (lots : Nat) : SupplementalTest :=
  .builder {Supp.developer lots with firstNonIncidentalUseOrLease := some ⟨2025,6,5⟩}

theorem fifty_thousand_threshold :
   resolve (supplementalTerms "75.5") (publicMonth 50000)=some (.includedKind false) ∧
   resolve (supplementalTerms "75.14") (publicMonth 50001)=some (.authorizedOnlyHere true) :=
   by decide +kernel

theorem special_state_value (x m assessed : Nat) :
  resolve (supplementalTerms "75.9") (.taxable x m (some assessed))=some (.carries assessed) := rfl

theorem rental_triggers_notice :
   resolve (supplementalTerms "75.12") (builderRent 5)=
     some (.builderStatus (some ⟨2025,6,5⟩) (some ⟨2025,7,20⟩) true) ∧
   resolve (supplementalTerms "75.12") (builderRent 4)=
     some (.builderStatus (some ⟨2025,5,1⟩) none false) := by decide +kernel

theorem supplemental_scope (k : String) (x : SupplementalTest) (v : SupplementalEffect) :
    resolve (supplementalTerms k) x=some v ↔ permits (supplementalTerms k) x v :=
  prescribed_effect (supplementalTerms k) x v
end TaxLaw.RealEstateLaw
