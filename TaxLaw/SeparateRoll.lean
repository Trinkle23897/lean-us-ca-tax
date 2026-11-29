import TaxLaw.RecordedSecurity
namespace TaxLaw.LevyAuthority
open SourceReading Procedure Merchants Lean
def firstSeparate (request : Date) := (California.Statute.plusDays 60 request).year + 1
def reached (request : Date) (fiscal : Nat) := decide (firstSeparate request ≤ fiscal)
theorem wait_sixty (d : Date) : reached d (California.Statute.plusDays 60 d).year=false := by
 unfold reached firstSeparate
 exact decide_eq_false (by omega)
structure Project where
 feeEstate2188_8 : Bool
 writtenStart : Date
 approvalCertified : Bool
 floorSchedulingAndMapFiled : Bool
 approvedCompleteStop : Option Date
 year : Nat
 interests : List Nat
 deriving ToJson,FromJson,Repr
inductive Reach where
 | priorRules | individualEstate | entireProject
 deriving Repr,ToJson,DecidableEq
structure Schedule where
 firstYear : Nat
 ceaseYear : Option Nat
 separate : Bool
 taxLienOn : Reach
 rollValues : List Nat
 defaultMayTransferEstate : Bool
 deriving Repr,ToJson,DecidableEq
def timePlan (p : Project) : Schedule :=
 let active := reached p.writtenStart p.year &&
   !(p.approvedCompleteStop.toList.any (reached · p.year))
 let estate := active && p.feeEstate2188_8
 ⟨firstSeparate p.writtenStart, p.approvedCompleteStop.map firstSeparate,active,
    if !active then .priorRules else if estate then .individualEstate else .entireProject,
    if !active then [] else if estate then p.interests else [p.interests.sum],estate⟩
def timeRoll (p : Project) : Except String Schedule :=
 if !p.writtenStart.valid || !p.approvalCertified || !p.floorSchedulingAndMapFiled ||
    p.approvedCompleteStop.toList.any (fun d => !d.valid || d.stamp<p.writtenStart.stamp) ||
    p.interests.isEmpty then
   .error "Verify eligibility, request, separate values, supporting filings and any approved termination."
 else .ok (timePlan p)
theorem total_assessed (p : Project) (h : (timePlan p).separate=true) :
 (timePlan p).rollValues.sum=p.interests.sum := by
 simp only [timePlan] at *
 simp [h]
 split <;> simp
theorem project_security (p : Project) (h : (timePlan p).separate=true)
 (hp : p.feeEstate2188_8=false) : (timePlan p).taxLienOn=.entireProject := by
 simp only [timePlan] at *
 simp [h,hp]
def condo : Article "CA:2188.3" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (inFee,writtenRecord,sameDivision) := q
    if inFee then "sole unit" else if writtenRecord && sameDivision then "fee interest and unit" else "outside agreement")⟩
def leasedPortion : Article "CA:2188.4" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (farmOrState,recorded,yearsIncludingRenewal,lesseeTax,preLienParty,boundaryOK,streetFrontage,expired,endRequested) := q
    !farmOrState && recorded && yearsIncludingRenewal≥15 && lesseeTax && preLienParty && boundaryOK && streetFrontage && !expired && !endRequested)⟩
def planned : Article "CA:2188.5" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (singleArea,allReserved,lot,currentCommonShare) := q
    if singleArea && allReserved then some (lot+currentCommonShare) else none)⟩
def proposed : Article "CA:2188.6" :=
  ⟨onFacts (fun q : Date × Bool × Bool =>
    let (plan,mapAndDeclarationRecorded,exemption) := q
    plan.stamp>19900101 && mapAndDeclarationRecorded && !exemption)⟩
def housing : Article "CA:2188.7" :=
  ⟨onFacts (fun q : Bool × Bool × Date × Nat × Bool × Bool × Bool =>
    let (approvedNotified,mapsComplete,applied,year,communityApartment,delinquent,unpaid) := q
    if approvedNotified && mapsComplete && reached applied year then some (communityApartment,lienRoute communityApartment delinquent unpaid) else none)⟩
def estate : Article "CA:2188.8" :=
  ⟨direct (fun p : Project => p.feeEstate2188_8) timeRoll⟩
def timeProject : Article "CA:2188.9" :=
  ⟨direct (fun p : Project => !p.feeEstate2188_8) timeRoll⟩
def parkPortions : Article "CA:2188.10" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Date × Nat × List Nat × Nat × Nat =>
    let (transferred,approvedBoard,allInformation,applied,year,values,cost,fee) := q
    if transferred && approvedBoard && allInformation && reached applied year then some (values.sum, min fee cost, California.Date.mk (year+1) 4 1) else none)⟩
def individualShares : Article "CA:2188.11" :=
  ⟨CivicProperty.institution "Separately assess undivided interests under Part 5 Chapter 3."⟩
end TaxLaw.LevyAuthority
