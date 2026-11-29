import TaxLaw.LegacyRights
namespace TaxLaw.Parcel
open SourceReading Procedure Merchants Lean
structure Franchise where
  cable53066OrVideo5840RightOfWay : Bool
  usesFranchisePortionAsEconomicRent : Bool
  comparableCombinedSale : Bool
  changeFilerAssessorRequestedMissingItems : Bool
  otherwise482Penalty : Nat
def franchiseValue : Article "CA:107.7" :=
  ⟨direct Franchise.cable53066OrVideo5840RightOfWay (fun x =>
    ("Capitalizing annual rent preferred. Intangible rights excluded. Assume necessary intangibles.",
     !x.usesFranchisePortionAsEconomicRent || x.comparableCombinedSale,
     if x.changeFilerAssessorRequestedMissingItems then min 5000 x.otherwise482Penalty else 0))⟩
inductive FlightAgreement where
  | noAction | operatingWithFacilityUnchanged | writtenOperatingOnly (months : Nat)
  | facilityNewRenewedExtendedOrAssigned (months : Nat)
  deriving Repr, DecidableEq, ToJson,FromJson
inductive Presumption where
  | none | noChange | presumeChange | change
  deriving Repr, DecidableEq, ToJson
def airportTerm (months1996 : Nat) : FlightAgreement → Presumption × Nat
  | .noAction => (.none,min months1996 240)
  | .operatingWithFacilityUnchanged => (.noChange,min months1996 240)
  | .writtenOperatingOnly m => (.change,max 60 (min m 180))
  | .facilityNewRenewedExtendedOrAssigned m => (.presumeChange,max 120 (min m 180))
structure Airport where
  publicCertifiedOperatorAdditionalNotExcluded : Bool
  regularOrTimelyEscape531FromApril1998 : Bool
  fiscalStart : Nat
  noDisplacing61bFinding : Bool
  agreement : FlightAgreement
  months1996 : Nat
  conformsB1Through3AndC : Bool
  netEconomicRentCapitalizedForTerm : Nat
  factoredBaseAfterPermittedWeightAdjustment : Nat
def airportApplies (x : Airport) := x.publicCertifiedOperatorAdditionalNotExcluded &&
    x.fiscalStart ≥ 1998 && x.regularOrTimelyEscape531FromApril1998 && x.noDisplacing61bFinding
def airportLimit (x : Airport) := min x.netEconomicRentCapitalizedForTerm x.factoredBaseAfterPermittedWeightAdjustment
def airportReading : Article "CA:107.9" :=
  ⟨direct airportApplies (fun x => (airportTerm x.months1996 x.agreement,
    if x.conformsB1Through3AndC then some (airportLimit x) else none,
    "Weight adjustment alone creates no ownership or term change"))⟩
theorem outside_term (q : Nat) (a : FlightAgreement) : (airportTerm q a).2 ≤ 240 := by
  cases a <;> simp only [airportTerm] <;> omega
theorem airport_base (x : Airport) : airportLimit x ≤ x.factoredBaseAfterPermittedWeightAdjustment :=
  Nat.min_le_right ..
end TaxLaw.Parcel
