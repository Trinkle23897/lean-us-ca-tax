import TaxLaw.AssessorTypes
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Parcel
deriving instance ToJson, FromJson for Parcel.Object
deriving instance Repr, ToJson, FromJson for Parcel.Asset

inductive Office where
  | state | county | city | schoolOrOtherDistrict | another
  deriving Repr, ToJson, FromJson, DecidableEq

structure Agency where
  office : Office
  assessesForTaxation : Bool
  leviesUponThePropertyItAssesses : Bool
  countyAssessesAndCollectsForIt : Bool
  deriving Repr, ToJson, FromJson

inductive Definition where
  | construction (contraryContext : Bool)
  | authorityToTaxTwice
  | asset (q : Asset)
  | fullValue (market cash constitution codeAuthorizedByConstitution : Bool)
  | interest (legal equitable : Bool)
  | map (isPlat : Bool)
  | equalization (countySupervisors sittingAsEqualizers : Bool)
  | taxing (q : Agency)
  | office (countyAssessingOfficer : Bool)
  | levy (enteredOnRoll : Bool)
  deriving Repr, ToJson, FromJson

inductive Defined where
  | includedHere | outsideThisTest | generalProvisionsControl
  | noAuthorityForDoubleTax | inactiveText | divisionControlsDespiteAnyOtherLaw
  deriving Repr, ToJson, DecidableEq

def listed (b : Bool) : Resolution Defined :=
  .onlyWhen b .outsideThisTest .includedHere

def classify : String → Definition → Option (Resolution Defined)
  | "101", .construction displaced =>
      some ⟨true,displaced,.outsideThisTest,.generalProvisionsControl,.outsideThisTest⟩
  | "102", .authorityToTaxTwice => some (.onlyWhen true .outsideThisTest .noAuthorityForDoubleTax)
  | "103", .asset x => some (listed x.privateOwnershipPossible)
  | "104", .asset x => some (listed (real x))
  | "105", .asset x => some (listed (x.privateOwnershipPossible && improved x.category))
  | "106", .asset x => some (listed (x.privateOwnershipPossible && !real x))
  | "105:contingent", .asset x =>
    some (.onlyWhen (active88 true) .inactiveText
      (listed (x.privateOwnershipPossible && improved x.category && !x.hypothetical83_5Solar)).result)
  | "106:contingent", .asset x =>
    some (.onlyWhen (active88 true) .inactiveText
      (listed (x.privateOwnershipPossible && (!real x || x.hypothetical83_5Solar))).result)
  | "110.5", .fullValue market cash law authorized => some (listed (market || cash || law || authorized))
  | "115", .interest legal equitable => some (listed (legal || equitable))
  | "116", .map plat => some (listed plat)
  | "119", .equalization board sits => some (listed (board && sits))
  | "121", .taxing a => some (listed (a.office == .state || a.office == .county || a.office == .city ||
                  (a.office == .schoolOrOtherDistrict && a.assessesForTaxation && a.leviesUponThePropertyItAssesses)))
  | "122", .taxing a => some (listed ((a.office == .city || a.office == .schoolOrOtherDistrict) &&
                                          a.countyAssessesAndCollectsForIt))
  | "128", .office officer => some (listed officer)
  | "136", .levy entered => some (.onlyWhen entered .outsideThisTest .divisionControlsDespiteAnyOtherLaw)
  | _,_ => none

def datePalms (age : Nat) : Definition :=
  .asset ⟨true,.fruitNutOrnamentalTreeOrVine false false (some age),false⟩

theorem separate_kinds (x : Asset) (property : x.privateOwnershipPossible) :
    resolve (classify "106") (.asset x)=some .includedHere ↔
    resolve (classify "104") (.asset x)=some .outsideThisTest := by
  cases h : real x <;> simp [resolve,classify,listed,Resolution.onlyWhen,Resolution.result,property,h]

theorem inactive_versions (x : Asset) :
    resolve (classify "105:contingent") (.asset x)=some .inactiveText ∧
    resolve (classify "106:contingent") (.asset x)=some .inactiveText := by
  simp [resolve,classify,Resolution.onlyWhen,Resolution.result,dormant]

theorem palm_eight :
    resolve (classify "105") (datePalms 7)=some .outsideThisTest ∧
    resolve (classify "105") (datePalms 8)=some .includedHere := by decide +kernel

theorem defined_by_division (k : String) (x : Definition) (v : Defined) :
    resolve (classify k) x=some v ↔ permits (classify k) x v :=
  prescribed_effect (classify k) x v
end TaxLaw.RealEstateLaw
