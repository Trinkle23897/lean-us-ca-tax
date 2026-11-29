import TaxLaw.StatutoryAuthority
namespace TaxLaw.Examination
open SourceReading Procedure Merchants Lean
structure Share where
  countedFormer : Nat
  countedTotal : Nat
  deriving Repr,ToJson,FromJson
def Share.valid (x : Share) := x.countedTotal>0 && x.countedFormer≤x.countedTotal
def Share.meets (x : Share) (percent : Nat) : Bool :=
  x.countedFormer*100 ≥ x.countedTotal*percent
structure Acquisition where
  first : Date
  last : Date
  coveredForeignPlanAndPropertyAcquisition : Bool
  substantialGroupBusinessInCountryOfOrganization : Bool
  vote : Share
  value : Share
  separateTestedEntityWouldBeExpatriated : Bool
  inversionGain : Nat
  otherwiseTaxableIncome : Int
  calendarYearAllLegalPersonStockAndTransactionAdjustmentsConfirmed : Bool
  deriving Repr,ToJson,FromJson
inductive Classification where
  | noTreatmentHere | surrogate | domestic
  deriving Repr,DecidableEq,ToJson
def relevant (a : Acquisition) :=
  a.coveredForeignPlanAndPropertyAcquisition &&
    a.last.stamp > (⟨2003,3,4⟩ : Date).stamp && !a.substantialGroupBusinessInCountryOfOrganization
def voteOrValue (a : Acquisition) (n : Nat) := a.vote.meets n || a.value.meets n
def category (a : Acquisition) : Classification :=
   if !relevant a then .noTreatmentHere
   else if voteOrValue a 80 then .domestic else if voteOrValue a 60 then .surrogate else .noTreatmentHere
def ends (a : Acquisition) := months a.last 120
def incomeFloor (a : Acquisition) :=
  if category a == .surrogate && a.separateTestedEntityWouldBeExpatriated &&
     a.first.year ≤ 2025 && 2025 ≤ (ends a).year then
      some (max a.otherwiseTaxableIncome a.inversionGain) else none
theorem stronger_threshold (a : Acquisition) (h : relevant a) (t : voteOrValue a 80) :
    category a = .domestic ∧ incomeFloor a = none := by simp [category,incomeFloor,h,t]
theorem at_least_gain (a : Acquisition) (n : Int) (h : incomeFloor a = some n) :
    (a.inversionGain : Int) ≤ n := by
  unfold incomeFloor at h
  split at h <;> simp_all
  omega
structure EntityEffect where
  acquirer : Classification
  endIfAcquirerSurrogate : Option Date
  taxableAfterFloorIfApplicable : Option Int
  deriving Repr,ToJson,DecidableEq
def effect7874 (a : Acquisition) : EntityEffect :=
  ⟨category a,if category a == .surrogate then some (ends a) else none,incomeFloor a⟩
def entityNature : Article "US:7874" :=
  ⟨direct (fun a : Acquisition => a.vote.valid && a.value.valid) effect7874⟩
def organization (a : Acquisition) : Except String EntityEffect := do
 if !a.calendarYearAllLegalPersonStockAndTransactionAdjustmentsConfirmed ||
    !a.first.valid || !a.last.valid || a.last.year>2025 || a.last.stamp<a.first.stamp ||
     !a.vote.valid || !a.value.valid then
    throw "Verify entity, related persons, plan, all stock exclusions and calendar-year 2025 dates."
 return effect7874 a
def reorganized (n year : Nat) : Acquisition :=
 let d : Date := ⟨year,11,12⟩
 ⟨d,d,true,false,⟨1,2⟩,⟨n,100⟩,true,25000,12000,true⟩
end TaxLaw.Examination
