import TaxLaw.RetailObjects
namespace TaxLaw.Levy
open SourceReading Procedure Merchants Lean
inductive Lodging where
  | ordinary
  | timeshare (ownerOrStatutoryGuest oldTaxedOnMay1PriorOrdinance : Bool)
  | membershipCamp (ownerOrStatutoryGuest : Bool)
  | localGovernmentFacility | stateParkSite
  | mobilehome (inPark employeeOfOperatorOrOwner : Bool)
  deriving Repr, DecidableEq, ToJson, FromJson
def coveredLodging : Lodging → Bool
  | .ordinary => true
  | .timeshare ow old => !ow || old
  | .membershipCamp ow => !ow
  | .mobilehome p employee => !p && !employee
  | _ => false
def guest (accompanied uncompensated exchange : Bool) := accompanied || uncompensated || exchange
def mobile : Lodging → Bool
  | .mobilehome .. => true
  | _ => false
structure Visit where
  typeOfRoom : Lodging
  countyTaxInsideIncorporatedArea : Bool
  continuousDaysUnderLocalRule : Nat
  otherwiseLevyAppliesLocalDetailsAndRoomBaseResolved : Bool
  occupantExemptUnderOfficialBusinessElection : Bool
  retainedCompliantDatedSignedStandardFormForGovernmentEmployee : Bool
  ratePPM : Nat
  rentAndPartOneFoodCents : Nat
  partOneFoodCents : Nat
  deriving Repr, ToJson, FromJson
def authorized (v : Visit) := coveredLodging v.typeOfRoom &&
  !v.countyTaxInsideIncorporatedArea && v.continuousDaysUnderLocalRule ≤ 30
def foodOut (v : Visit) := v.rentAndPartOneFoodCents-v.partOneFoodCents
def rentBase (v : Visit) :=
  if authorized v && !v.occupantExemptUnderOfficialBusinessElection then foodOut v else 0
structure Stay where
  stateStatuteAllows : Bool
  ownerPresumedNotLiableRebuttable : Bool
  rentBaseCents : Nat
  localTaxCents : Nat
  deriving Repr, ToJson, DecidableEq
def stay (v : Visit) : Stay :=
  let own := !mobile v.typeOfRoom && v.retainedCompliantDatedSignedStandardFormForGovernmentEmployee
  ⟨authorized v,own,rentBase v,rentBase v*v.ratePPM/1000000⟩
def eligibleInvoice (v : Visit) := v.otherwiseLevyAppliesLocalDetailsAndRoomBaseResolved &&
  v.partOneFoodCents ≤ v.rentAndPartOneFoodCents && v.ratePPM > 0 && v.continuousDaysUnderLocalRule > 0 &&
  rentBase v*v.ratePPM%1000000 == 0 &&
  !(mobile v.typeOfRoom && (v.occupantExemptUnderOfficialBusinessElection ||
     v.retainedCompliantDatedSignedStandardFormForGovernmentEmployee || v.partOneFoodCents > 0))
def transient : Article "CA:7280" :=
  ⟨direct (fun v => eligibleInvoice v && !mobile v.typeOfRoom) stay⟩
def cityCredit : Article "CA:7280.5" :=
  ⟨direct (fun ordinanceConformsAdoptedCityAndAgency : Bool × Date × Nat × Nat => ordinanceConformsAdoptedCityAndAgency.1)
    (fun x => (Local.qNext (California.Statute.plusDays 180 x.2.1),x.2.2.1 - x.2.2.2))⟩
def transientMobile : Article "CA:7281" :=
  ⟨direct (fun v => eligibleInvoice v && mobile v.typeOfRoom) stay⟩
def camping : Article "CA:7282" :=
  ⟨direct (fun a : Lodging => a == .stateParkSite) (fun _ => false)⟩
def meals : Article "CA:7282.3" :=
  ⟨direct (fun x : Visit => !mobile x.typeOfRoom && x.partOneFoodCents ≤ x.rentAndPartOneFoodCents) foodOut⟩
def boardCollection : Article "CA:7283" :=
  ⟨direct (fun delinquency : Bool => delinquency)
    (fun _ => "County board may establish collection procedures by ordinance or resolution")⟩
theorem beyond_thirty (v : Visit) (h : v.continuousDaysUnderLocalRule > 30) :
    (stay v).localTaxCents = 0 := by simp [stay,rentBase,authorized,Nat.not_le.mpr h]
theorem no_meal_overlap (v : Visit) (h : v.partOneFoodCents ≤ v.rentAndPartOneFoodCents) :
    (stay v).rentBaseCents + v.partOneFoodCents ≤ v.rentAndPartOneFoodCents := by
  simp only [stay,rentBase,foodOut]; split <;> omega
def occupy (v : Visit) : Except String Stay := do
  if !eligibleInvoice v then throw "Check local ordinance, authority, days, price and food subject to Part 1. Exact cents only."
  return stay v
def room (n : Nat) (place : Lodging) : Visit :=
  ⟨place,false,n,true,false,false,120000,525000,25000⟩
end TaxLaw.Levy
