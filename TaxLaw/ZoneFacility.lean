import TaxLaw.Empowerment
namespace TaxLaw.Elections
open SourceReading
open California (Date)

structure FacilityIssue where
  shareOnEligibleZoneFacility : Markets.Fraction
  principalAndIssuerGoodFaithCuredWithinReasonableTime : Bool
  additionalDesignationEffective : Bool
  allocatedMaximumSameZone : Nat
  allocatedMaximumAll : Nat
  totalDesignatedFace : Nat
  rural : Bool
  population : Nat
def specialCapacity (b : FacilityIssue) :=
  if b.rural then 60000000 else if b.population < 100000 then 130000000 else 230000000
def enlarged (x : FacilityIssue) := x.additionalDesignationEffective && x.totalDesignatedFace ≤ specialCapacity x
def zoneExemptFacility (q : FacilityIssue) :=
  let share := q.shareOnEligibleZoneFacility
  share.valid && (20*share.owned ≥ 19*share.total || q.principalAndIssuerGoodFaithCuredWithinReasonableTime) &&
   (enlarged q || (q.allocatedMaximumSameZone ≤ 3000000 && q.allocatedMaximumAll ≤ 20000000))
def developmentBond : Article "US:1394" :=
  ⟨direct zoneExemptFacility (fun q => (true,enlarged q))⟩
theorem outside_allocation (b : FacilityIssue) (h : b.allocatedMaximumSameZone > 3000000)
    (yes : zoneExemptFacility b) : enlarged b := by simp [zoneExemptFacility] at yes; grind

-- These two incentives ended earlier than the wage credit.
def extra179 (year cost : Nat) :=
  if year ≤ 2020 then (min 35000 cost, cost) else (0,2*cost)  -- second column in half dollars
def equipment : Article "US:1397A" :=
  ⟨direct (fun x : Bool × Nat × Nat => x.1) (fun x => extra179 x.2.1 x.2.2)⟩
structure SwapZone where
  beginYear : Nat
  electedSameEligibleZoneAsset : Bool
  noOrdinaryOrNonintegralRealOrIntangible : Bool
  heldOverYearWithout1223 : Bool
  daysAfterSale : Nat
  proceeds : Nat
  gain : Nat
  newCost : Nat
  previouslyUsed : Nat
def zoneRollover (x : SwapZone) :=
  x.beginYear ≤ 2020 && x.electedSameEligibleZoneAsset && x.noOrdinaryOrNonintegralRealOrIntangible &&
    x.heldOverYearWithout1223 && x.daysAfterSale < 60
def zoneRecognized (p : SwapZone) :=
  if zoneRollover p then min p.gain (p.proceeds-(p.newCost-p.previouslyUsed)) else p.gain
def zoneSales : Article "US:1397B" :=
  ⟨direct (fun x : SwapZone => x.gain ≤ x.proceeds)
     (fun x => (zoneRecognized x,x.gain-zoneRecognized x))⟩
theorem expired_benefits (x : SwapZone) (after : x.beginYear > 2020) (v : Nat) :
    zoneRecognized x = x.gain ∧ extra179 x.beginYear v = (0,2*v) := by
  have e : ¬x.beginYear ≤ 2020 := by omega
  simp [zoneRecognized,zoneRollover,extra179,e]
end TaxLaw.Elections
