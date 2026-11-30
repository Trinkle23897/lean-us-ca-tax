import TaxLaw.AppraisalWindow
import TaxLaw.CountyOwnershipStatements
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Parcel (Filed Ground)
open Procedure (months)

inductive Objection where
  | valuation (x : Filed) (correctedPost1975 : Bool)
  | reporting (x : LocalNotice)
  | toAgency (taxOrAssessmentDelinquency : Bool) (executed statuteBecameEffective : Date)
             (properChallengeStarted : Option Date) (courtHeldInvalid : Bool)
  | byAgency (taxSale : Bool) (soldToAgency : Option Date) (issued recorded : Date)
             (shorterCodeDeadline : Option Date) (proceedingStarted : Date)
  deriving Repr, ToJson, FromJson

inductive Reviewable where
  | outside
  | mayChallenge (eligible : Bool) (reductionFromIfGranted : Option Nat)
      (constructionInProgressOnly : Bool) (section51NewValueChallengePreserved : Bool)
  | underArticleTwoPointFive (obligation : Statement)
  | conclusivelyValid (presumed : Bool) (lastNominal : Date)
  | timelySuitOrDefenseNo351Through358 (within : Bool) (lastNominal : Date)
  deriving Repr, ToJson, DecidableEq

def latestOf (a b : Date) := if a.stamp < b.stamp then b else a

def properBase (x : Filed) (post : Bool) :=
  match x.reason with
  | .corrected _ => post
  | reason => Parcel.newBase reason

def baseAppeal (k : String) : Objection → Option (Resolution Reviewable)
  | .valuation f modern => do
    guard (f.year≥1975 && ["80","81","82"].contains k)
    let progress := match f.reason with | .inProgress _ => true | _ => false
    let done := match f.reason with | .completed _ => true | _ => false
    let inScope := (k=="80" && !progress) || (k=="81" && properBase f modern) ||
                   (k=="82" && (progress || done))
    return ⟨inScope,!Parcel.canApply f,.outside,.mayChallenge true (some f.year) progress (!progress),
                                                .mayChallenge false none progress (!progress)⟩
  | .reporting n => do
    guard (k=="90")
    let v ← resolve (countyNotice "480") n
    return .onlyWhen true .outside (.underArticleTwoPointFive v)
  | .toAgency delinquent signed start filed invalid => do
    guard (k=="175" && signed.valid && start.valid && filed.all Date.valid)
    let last := months (latestOf signed start) 12
    let timely := filed.any (fun d => signed.stamp ≤ d.stamp && d.stamp ≤ last.stamp)
    return ⟨delinquent,timely && invalid,.outside,.conclusivelyValid true last,.conclusivelyValid false last⟩
  | .byAgency taxSale bought issued recorded earlier begun => do
    guard (k=="177" && issued.valid && recorded.valid && begun.valid && earlier.all Date.valid &&
         issued.stamp≤recorded.stamp && bought.all (fun d => d.valid && d.stamp ≤ issued.stamp))
    let earlyDeed := bought.any (fun d => issued.stamp≤(months d 60).stamp)
    let yearLimit := months (latestOf recorded ⟨1954,6,1⟩) 12
    let short := earlier.getD yearLimit
    let last := if short.stamp < yearLimit.stamp then short else yearLimit
    return ⟨taxSale,earlyDeed,.outside,.timelySuitOrDefenseNo351Through358 (begun.stamp≤last.stamp) last,.outside⟩

theorem four_years_after_correction (a f : Nat) (regular concluded : Bool) :
    Parcel.canApply ⟨.corrected a,f,regular,concluded⟩ ↔
      regular ∧ concluded=false ∧ a≤f ∧ f≤a+3 := by
  simp [Parcel.canApply,Parcel.period]
  grind

theorem different_construction_rights (y delay : Nat) (nextYear : 0<delay) :
    Parcel.period (.inProgress y) (y+delay)=false ∧
      (Parcel.period (.completed y) (y+delay) ↔ delay≤3) :=
  Parcel.finish_appeal y delay nextYear

def buildingAppeal (done : Bool) (yearsPast : Nat) : Objection :=
  .valuation ⟨if done then .completed 2025 else .inProgress 2025,2025+yearsPast,true,false⟩ true

def earlyDeed (passed : Bool) : Objection :=
  .byAgency true (some ⟨2019,3,2⟩) ⟨if passed then 2025 else 2023,3,2⟩
       ⟨2025,3,5⟩ (some ⟨2025,10,2⟩) ⟨2026,1,10⟩

theorem shorter_time_or_exception :
    resolve (baseAppeal "177") (earlyDeed false) = some .outside ∧
    resolve (baseAppeal "177") (earlyDeed true) =
       some (.timelySuitOrDefenseNo351Through358 false ⟨2025,10,2⟩) := by decide +kernel

theorem valuation_review (k : String) (x : Objection) (v : Reviewable) :
    resolve (baseAppeal k) x=some v ↔ permits (baseAppeal k) x v :=
  prescribed_effect (baseAppeal k) x v
end TaxLaw.RealEstateLaw
