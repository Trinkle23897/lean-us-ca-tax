import TaxLaw.ClosingStatements
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
inductive SourceOfGift where
  | oneNraOrEstateAndRelated | allForeignCompaniesPartnershipsAndRelated
  deriving Repr,DecidableEq,ToJson,FromJson
structure Imports where
  donors : SourceOfGift
  treatedAsForeignGifts : List Nat
  additionalExcluded2503eDirectPayments : Nat
  additionalTrustDistributionProperlyReturned6048c : Nat
  monthsOfFailureOnEntireGroup : Nat
  reasonableCauseWithoutWillfulNeglect : Bool
  individualUSPerson2025OneNonoverlappingUnitExclusionsAndFilingHistoryEstablished : Bool
  deriving Repr,ToJson,FromJson
def threshold3520 (k : SourceOfGift) :=
  if k==.oneNraOrEstateAndRelated then 100000 else 20116
def payable6039 (gross monthsLate : Nat) := gross*(5*min monthsLate 5)
theorem failure_limit (gross n : Nat) : payable6039 gross n ≤ gross*25 := by
  apply Nat.mul_le_mul_left; omega
structure Findings where
  grossGiftsInUnit : Nat
  thresholdDollars : Nat
  partIVFromUnit : Bool
  entriesOfUnit : Nat
  stateThatNoneExceeds5000 : Bool
  secretaryDeterminesConsequencesForFailure : Bool
  potentialAdditionOnDemandCents : Nat
  deriving Repr,DecidableEq,ToJson
def foreignValue (q : Imports) : Findings :=
  let n := q.treatedAsForeignGifts.sum
  let floor := threshold3520 q.donors
  let need := decide (n>floor)
  let each := q.donors==.allForeignCompaniesPartnershipsAndRelated
  let report := if need then (q.treatedAsForeignGifts.filter (fun a => each || a>5000)).length else 0
  let failed := need && q.monthsOfFailureOnEntireGroup>0 && !q.reasonableCauseWithoutWillfulNeglect
  ⟨n,floor,need,report,need && !each && report==0,failed,
    if failed then payable6039 n q.monthsOfFailureOnEntireGroup else 0⟩
theorem separate_reports (q : Imports) (a b : Nat) :
    foreignValue {q with
      additionalExcluded2503eDirectPayments := a, additionalTrustDistributionProperlyReturned6048c := b} = foreignValue q := rfl
def foreignAnnual : Article "US:6039F" := ⟨direct Imports.individualUSPerson2025OneNonoverlappingUnitExclusionsAndFilingHistoryEstablished foreignValue⟩
def externalGifts (q : Imports) : Except String Findings :=
  if q.individualUSPerson2025OneNonoverlappingUnitExclusionsAndFilingHistoryEstablished &&
      !q.treatedAsForeignGifts.contains 0 then .ok (foreignValue q)
  else .error "Verify donor classification, related-party aggregation, direct payments, distributions and filing history."
def donations (company : Bool) (items : List Nat) (periods : Nat) : Imports :=
  ⟨if company then .allForeignCompaniesPartnershipsAndRelated else .oneNraOrEstateAndRelated,
    items,12000,10000,periods,false,true⟩
structure OverseasTrust where
  reportableEventDate : Option Date
  laterDayPrescribed : Option Date
  responsible : Bool
  treatedAsUSOwnerAnyTime : Bool
  receivesDistribution : Bool
  overrideApplies : Bool
def overseas : Article "US:6048" :=
  ⟨direct (fun q : OverseasTrust => !q.overrideApplies)
    (fun q => (if q.responsible then q.reportableEventDate.map
     (fun d => q.laterDayPrescribed.getD (California.Statute.plusDays 90 d)) else none,
     q.treatedAsUSOwnerAnyTime,q.receivesDistribution))⟩
def usRealInterests : Article "US:6039C" :=
  ⟨onFacts (fun q : Nat × Bool × Bool => let (maxDirectFMV,usBusinessDuringYear,requiredByRegulations) := q
    maxDirectFMV≥50000 && !usBusinessDuringYear && requiredByRegulations)⟩
def passportNotice : Article "US:6039E" :=
  ⟨direct (fun q : Nat × Bool => !q.2)
    (fun (requiredFailuresAfterRegulations,_reasonableCauseNotWillful) => 500*requiredFailuresAfterRegulations)⟩
end TaxLaw.ReturnsData
