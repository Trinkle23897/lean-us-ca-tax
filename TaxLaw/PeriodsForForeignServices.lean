import TaxLaw.CompanyBusinessTests
import TaxLaw.WagesAbroad

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
-- Rev. Proc. 2026-16 §3, for taxable year 2025.
inductive AdverseArea where
  | haiti | ukraine | drCongo | southSudan | iraq | lebanon | mali
  deriving Repr, ToJson, FromJson
def waiverBegins : AdverseArea → Date
  | .haiti | .ukraine => ⟨2025,1,1⟩
  | .drCongo => ⟨2025,1,28⟩
  | .southSudan => ⟨2025,3,7⟩
  | .iraq => ⟨2025,6,11⟩
  | .lebanon => ⟨2025,6,22⟩
  | .mali => ⟨2025,10,30⟩
structure EarlyDeparture where
  area : AdverseArea
  arrived : Date
  left : Date
  departureCausedByConditionsAndExpectedToQualify : Bool
  deriving Repr, ToJson, FromJson
def waiverDays (d : EarlyDeparture) : Nat :=
  let start := waiverBegins d.area
  if d.departureCausedByConditionsAndExpectedToQualify && d.arrived.valid && d.left.valid2025 &&
     d.arrived.stamp ≤ start.stamp && start.stamp ≤ d.left.stamp then
     civilDay d.left+1 - max (civilDay ⟨2025,1,1⟩) (civilDay d.arrived)
  else 0
structure OverseasPeriod where
  foreign162Home : Bool
  usAbode : Bool := false
  designatedZoneSupportsArmedForces : Bool := false
  citizenOrResident : Bool
  citizenOrTreatyEligibleResident : Bool
  establishedResidentIncludingWholeTaxYear : Bool := false
  submittedForeignNonresidenceStatement : Bool := false
  relievedAsNonresidentThere : Bool := false
  fullForeignDays12 : Nat
  blockedFullDays12 : Nat := 0
  qualifyingPeriodDays2025IgnoringRestrictions : Nat
  prohibitedPeriodDays2025 : Nat := 0
  prohibitoryTravelRegulationsApply : Bool := false
  noTravelViolation : Bool := false
  departed : Option EarlyDeparture := none
  verifiedResidencePeriodsAndOverlappingDayCounts : Bool
  deriving Repr, ToJson, FromJson
def disclaimedResidence (p : OverseasPeriod) :=
  p.submittedForeignNonresidenceStatement && p.relievedAsNonresidentThere
def barredTravel (p : OverseasPeriod) := p.prohibitoryTravelRegulationsApply && !p.noTravelViolation
def hasForeignTaxHome (p : OverseasPeriod) :=
  p.foreign162Home && (!p.usAbode || p.designatedZoneSupportsArmedForces)
def bonaFide911 (p : OverseasPeriod) : Foreign.Test :=
  .residence p.citizenOrTreatyEligibleResident
    (p.establishedResidentIncludingWholeTaxYear && !disclaimedResidence p)
def physical911 (p : OverseasPeriod) : Foreign.Test :=
  .presence p.citizenOrResident (p.fullForeignDays12-(if barredTravel p then p.blockedFullDays12 else 0))
def ordinary911 (p : OverseasPeriod) :=
  if Foreign.meets (bonaFide911 p) then bonaFide911 p else physical911 p
def count911 (p : OverseasPeriod) :=
  let n := p.qualifyingPeriodDays2025IgnoringRestrictions
  let ordinary := Foreign.meets (ordinary911 p)
  let limit := if ordinary then 365 else (p.departed.map waiverDays).getD 0
  if p.verifiedResidencePeriodsAndOverlappingDayCounts && hasForeignTaxHome p && p.citizenOrResident &&
     p.fullForeignDays12 ≤ 366 && p.blockedFullDays12 ≤ p.fullForeignDays12 && n ≤ limit &&
     p.prohibitedPeriodDays2025 ≤ n then
    n-(if barredTravel p then p.prohibitedPeriodDays2025 else 0)
  else 0

inductive ReceiptForeignWork where
  | employee | selfService | mixedBusiness | pension | government | plans402b403c | companyProfit
  deriving DecidableEq, Repr, ToJson, FromJson
structure OverseasPay where
  source : ReceiptForeignWork
  amount : Nat
  serviceYear : Nat := 2025
  foreignSourceInEligiblePeriod : Bool := true
  prohibitedPeriod : Bool := false
  reasonableServiceComponentIfMixed : Nat := 0
  deriving Repr, ToJson, FromJson
def laborValue (p : OverseasPay) :=
  match p.source with
  | .employee | .selfService => p.amount
  | .mixedBusiness => min p.reasonableServiceComponentIfMixed (3*p.amount/10)
  | _ => 0
def qualifiedLabor (barred : Bool) (year : Nat) (p : OverseasPay) :=
  if p.serviceYear == year && p.foreignSourceInEligiblePeriod && !(barred && p.prohibitedPeriod)
  then laborValue p else 0
def ordinaryPeriod (days : Nat) : OverseasPeriod :=
  {foreign162Home := true,citizenOrResident := true,citizenOrTreatyEligibleResident := true,
   fullForeignDays12 := days,qualifyingPeriodDays2025IgnoringRestrictions := 365,
   verifiedResidencePeriodsAndOverlappingDayCounts := true}
def departureMarch (day : Nat) : OverseasPeriod :=
  {ordinaryPeriod 65 with
    qualifyingPeriodDays2025IgnoringRestrictions := 65,
    departed := some ⟨.southSudan,⟨2025,1,1⟩,⟨2025,3,day⟩,true⟩}
theorem count_presence_and_departure :
    count911 (ordinaryPeriod 329) = 0 ∧ count911 (ordinaryPeriod 330) = 365 ∧
    count911 (departureMarch 6) = 0 ∧ count911 (departureMarch 7) = 65 ∧
    count911 {(ordinaryPeriod 330) with usAbode := true} = 0 := by decide +kernel
theorem service_component_bounded (p : OverseasPay) (h : p.source = .mixedBusiness) :
    laborValue p ≤ p.reasonableServiceComponentIfMixed ∧ 10*laborValue p ≤ 3*p.amount := by
  simp only [laborValue,h]; omega
end TaxLaw.CorporateEarningsLaw
