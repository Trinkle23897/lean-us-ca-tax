import TaxLaw.MarketEntries
import TaxLaw.CollectionClock

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive ProsecutionClass where
  | ordinary | fraud | intentional | falseAssistance | willfulDefault | falseStatement | obstruction | responsibleOfficer | conspiracy
  deriving Repr, DecidableEq, ToJson, FromJson

structure EarningsCorrection where
  sameError : Bool
  oneAuthorizedOtherBarred : Bool
  compromise : Bool
  openCorrection : Nat
  opposing : Nat
  deriving Repr, ToJson, FromJson
structure ProsecutionDates where
  deemedOccurrence : California.Date
  charge : ProsecutionClass
  outsideOrSection3290 : List Remedy.Stay
  complaint : Option California.Date
  deriving Repr, ToJson, FromJson
def finalProsecutionDay (x : ProsecutionDates) : Option California.Date := do
  let sorted := x.outsideOrSection3290.mergeSort (fun a b => a.firstApplicable.stamp ≤ b.firstApplicable.stamp)
  guard (x.deemedOccurrence.valid && Remedy.acceptable sorted && x.complaint.all California.Date.valid)
  let endDay := Procedure.months x.deemedOccurrence (if x.charge == .ordinary then 36 else 72)
  let acc := sorted.foldl (Remedy.extend (civilDay endDay)) ⟨civilDay x.deemedOccurrence,0⟩
  let extended := California.Statute.plusDays acc.suspended endDay
  let complaint := x.complaint.filter (fun d => x.deemedOccurrence.stamp ≤ d.stamp && d.stamp ≤ extended.stamp)
  return Procedure.later extended (complaint.map (fun d => Procedure.months d 9))
inductive OtherLimit where
  | correction (dollars : Nat)
  | date (last : Option California.Date)
  deriving Repr, DecidableEq, ToJson
def filedComplaint : ProsecutionDates := ⟨⟨2025,2,1⟩,.ordinary,[],some ⟨2028,2,1⟩⟩
theorem complaint_within_prosecution_limit :
    finalProsecutionDay filedComplaint = some ⟨2028,11,1⟩ ∧
    finalProsecutionDay { filedComplaint with complaint := some ⟨2028,2,2⟩ } = some ⟨2028,2,1⟩ :=
  by decide +kernel

def selfEmploymentOverlapValue (x : EarningsCorrection) : OtherLimit :=
  .correction
    (if x.sameError && x.oneAuthorizedOtherBarred && !x.compromise then x.openCorrection-x.opposing else x.openCorrection)

def prosecutionLimitValue (x : ProsecutionDates) : OtherLimit :=
  .date (finalProsecutionDay x)

def criminalReferencesValue (x : ProsecutionDates) : OtherLimit :=
  .date (finalProsecutionDay x)


def selfEmploymentOverlapRows (x : EarningsCorrection) : TradeRows :=
  let v := selfEmploymentOverlapValue x
  let ok (b : Bool) := traceIf b "Correct chapter 2 / §3101 error"

  [[ok x.sameError],
   [ok x.sameError],
   [valueIf x.sameError x.opposing],
   [ok (x.oneAuthorizedOtherBarred && !x.compromise)],
   [valueIf true (match v with | .correction n => n | _ => 0 : Nat)],
   [checkIf true "§§1402(b), 3121(a)"]]

def prosecutionLimitRows (x : ProsecutionDates) : TradeRows :=
  let limitDay := finalProsecutionDay x
  let date (b : Bool) := dateIf (b && limitDay.isSome) (limitDay.getD x.deemedOccurrence)

  [[date true],
   [date (x.charge == .fraud)],
   [date (x.charge == .intentional)],
   [date (x.charge == .falseAssistance)],
   [date (x.charge == .willfulDefault)],
   [date (x.charge == .falseStatement)],
   [date (x.charge == .obstruction)],
   [date (x.charge == .responsibleOfficer)],
   [date (x.charge == .conspiracy)],
   [date true, checkIf true "§6513 date; excluded days and timely complaint"]]

def criminalReferencesRows (x : ProsecutionDates) : TradeRows :=


  [[checkIf x.deemedOccurrence.valid "2462 of Title 28 of the United States Code"],
   [checkIf x.deemedOccurrence.valid "7508"],
   [checkIf x.deemedOccurrence.valid "3287 of Title 18 "]]

inductive RelatedTimeLimitsQuestion where
  | selfEmploymentOverlap (facts : EarningsCorrection)
  | prosecutionLimit (facts : ProsecutionDates)
  | criminalReferences (facts : ProsecutionDates)
  deriving Repr, ToJson, FromJson

def relatedTimeLimitsPlan : RelatedTimeLimitsQuestion → Plan TradeEffect
  | .selfEmploymentOverlap x => ⟨"US:6521",selfEmploymentOverlapRows x⟩
  | .prosecutionLimit x => ⟨"US:6531",prosecutionLimitRows x⟩
  | .criminalReferences x => ⟨"US:6533",criminalReferencesRows x⟩

abbrev relatedTimeLimitsRule := readPlan relatedTimeLimitsPlan
theorem relatedTimeLimits_cases (k : String) (x : RelatedTimeLimitsQuestion) (v : Judgments TradeEffect) :
    resolve (relatedTimeLimitsRule k) x = some v ↔ permits (relatedTimeLimitsRule k) x v :=
  prescribed_effect _ _ _

def relatedTimeLimitsAnswer (x : RelatedTimeLimitsQuestion) :=
  some (match x with
    | .selfEmploymentOverlap q => selfEmploymentOverlapValue q
    | .prosecutionLimit q => prosecutionLimitValue q
    | .criminalReferences q => criminalReferencesValue q)

def relatedTimeLimitsCalcRule (k : String) (x : RelatedTimeLimitsQuestion) : Option (Resolution OtherLimit) := do
  let ok : Bool := match x with
    | .selfEmploymentOverlap _ => k == "US:6521"
    | .prosecutionLimit _ => k == "US:6531"
    | .criminalReferences _ => k == "US:6533"
  guard ok
  let r ← relatedTimeLimitsAnswer x
  return .onlyWhen true r r

theorem relatedTimeLimitsCalc_exact (k : String) (x : RelatedTimeLimitsQuestion) (r : OtherLimit) :
    resolve (relatedTimeLimitsCalcRule k) x = some r ↔ permits (relatedTimeLimitsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
