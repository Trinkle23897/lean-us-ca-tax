import TaxLaw.CheckCaliforniaCalendarPowers
import TaxLaw.AfterDisasterBill

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck California StateProcedureLaw

def eligibleDistrict (quake : Bool) (d : DeclaredDisaster) : Prop :=
  d.county ≠ "" ∧ d.countyOrdinance170 ∧ d.proclaimedByGovernorForThisDisaster ∧
    (quake → d.ordinanceCoversQuakeAftershockAndFire ∧ d.october1989EarthquakeOrAftershock ∧
      d.firstOccurrence.year = 1989)

theorem declared_agrees (q : Bool) (d : DeclaredDisaster) :
    declaredCounty q d = true ↔ eligibleDistrict q d := by
  simp [eligibleDistrict,declaredCounty,declarationCovered,ordinanceForDisaster]; grind

def assessablePart (q : Bool) (d : DeclaredDisaster) (p : DisasterParcel) : Prop :=
  (p.kind = .realty ∨ p.kind = .manufacturedHome) ∧
  match p.assessedPart with
  | .parcel => True
  | .changeOfOwnership t | .newConstruction t =>
    t.valid ∧ (q → t.stamp < 19891017) ∧ (¬q → t.stamp < d.firstOccurrence.stamp)

theorem parcelKind_agrees (q : Bool) (d : DeclaredDisaster) (p : DisasterParcel) :
    coveredParcelKind q d p = true ↔ assessablePart q d p := by
  cases h : p.assessedPart <;> cases k : p.kind <;> cases q <;>
    simp [assessablePart,coveredParcelKind,h,k]

/-- Section 197 and the former section 194 before the 2004 increase use $5,000.
    The separate threshold for an actual section 170 reassessment still applies. -/
def severity (q oldLimit : Bool) (p : DisasterParcel) : Bool :=
  let home := if q then p.homeownersMarch1989 else p.homeownersAtLastLienDate
  let v : Parcel.Damaged := ⟨false,false,home,p.lastDamaged,p.beforeDollars,p.damageDollars⟩
  substantialDeclaredDamage (q || oldLimit) v

def substantialLoss (q oldLimit : Bool) (p : DisasterParcel) : Prop :=
  let home := (q ∧ p.homeownersMarch1989) ∨ (¬q ∧ p.homeownersAtLastLienDate)
  let maxThreshold := if q ∨ oldLimit then 5000 else 10000
  0 < p.beforeDollars ∧
   ((home ∧ p.damageDollars * 10 ≥ min p.beforeDollars (10 * maxThreshold)) ∨
    (¬home ∧ p.damageDollars * 100 ≥ 20 * p.beforeDollars))

theorem severity_agrees (q old : Bool) (p : DisasterParcel) :
    severity q old p = true ↔ substantialLoss q old p := by
  cases q <;> cases old <;>
    simp [severity,substantialLoss,substantialDeclaredDamage,Parcel.substantial] <;> grind

def disasterAsset (q oldLimit : Bool) (d : DeclaredDisaster) (p : DisasterParcel) : Bool :=
  let v := parcelDamageRecord q d p
  v.governorEmergencyForCountyAndDisasterAnd170Ordinance &&
    v.ownerAcquiredNotAfterLastDisasterAndEligibleKind && severity q oldLimit p

def entitledProperty (q oldLimit : Bool) (d : DeclaredDisaster) (p : DisasterParcel) : Prop :=
  p.county = d.county ∧ eligibleDistrict q d ∧ assessablePart q d p ∧
    substantialLoss q oldLimit p ∧ p.causedByDisaster ∧
    p.lastDamaged.valid ∧ p.acquiredByClaimant.valid ∧ d.firstOccurrence.valid ∧ d.lastOccurrence.valid ∧
    p.lastDamaged.stamp ≥ d.firstOccurrence.stamp ∧ p.lastDamaged.stamp ≤ d.lastOccurrence.stamp ∧
    (¬q → p.acquiredByClaimant.stamp ≤ d.lastOccurrence.stamp) ∧
    (q → p.acquiredByClaimant.stamp ≤ 19891017 ∧ p.lastDamaged.year = 1989)

theorem asset_agrees (q old : Bool) (d : DeclaredDisaster) (p : DisasterParcel) :
    disasterAsset q old d p = true ↔ entitledProperty q old d p := by
  cases q <;>
    simp [disasterAsset,parcelDamageRecord,sameDamagedCounty,parcelDisasterDates,entitledProperty,
      acquisitionCutoff,declared_agrees,parcelKind_agrees,severity_agrees] <;> grind

theorem baseAsset (q : Bool) (d : DeclaredDisaster) (p : DisasterParcel) :
    qualifiesAsDisasterParcel q d p = disasterAsset q false d p := by
  simp [qualifiesAsDisasterParcel,disasterAsset,severity,substantialDeclaredDamage,
        Parcel.substantial,parcelDamageRecord]

theorem earlier_damage_threshold :
    let d := declaredExample "Napa" ⟨2000,9,3⟩
    let p := {damagedHome "Napa" ⟨2000,9,3⟩ with damageDollars := 5000}
    disasterAsset false true d p ∧ ¬disasterAsset false false d p ∧
      ¬disasterAsset false true d {p with acquiredByClaimant := ⟨2000,9,4⟩} ∧
      ¬disasterAsset false true d {p with homeownersAtLastLienDate := false} := by decide +kernel

end TaxLaw.CheckCalifornia
