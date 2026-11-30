import TaxLaw.AirportValue
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Parcel (Legacy LeaseValue Franchise Airport FlightAgreement Presumption)
deriving instance Repr, ToJson, FromJson for Franchise, Airport

inductive LeaseTest where
  | exemptOwner (x : Legacy)
  | franchise (x : Franchise)
  | operator (x : Airport)
  deriving Repr, ToJson, FromJson

inductive LeaseResult where
  | outside
  | assessLesseeAtSameProportion (value : Nat)
  | excludedProductionShare (net : Nat)
  | preferCapitalizedRentOmitIntangibles (presumptionLost : Bool) (disclosurePenalty : Nat)
  | beforeAnyRebuttal (changeStatus : Presumption) (months : Nat)
       (assessed : Option Nat) (weightAloneChangesOwnershipOrTerm : Bool)
  deriving Repr, ToJson, DecidableEq

def franchisePenalty (x : Franchise) :=
  if x.changeFilerAssessorRequestedMissingItems then min 5000 x.otherwise482Penalty else 0

def leaseValueRule : String → LeaseTest → Option (Resolution LeaseResult)
  | k,.exemptOwner x => do
    let y ← (Parcel.legacy x).toOption
    match k with
    | "107.1" =>
      return .onlyWhen y.under107_1 .outside
        (.assessLesseeAtSameProportion (x.openMarket-x.unexpiredRentPresentValue))
    | "107.2" =>
      return .onlyWhen y.under107_2 .outside (.excludedProductionShare (Parcel.excludedRoyalties x))
    | "107.3" =>
      return .onlyWhen y.under107_3 .outside (.excludedProductionShare (Parcel.excludedRoyalties x))
    | _ => none
  | "107.7",.franchise f =>
    some (.onlyWhen f.cable53066OrVideo5840RightOfWay .outside
       (.preferCapitalizedRentOmitIntangibles
        (!f.usesFranchisePortionAsEconomicRent || f.comparableCombinedSale) (franchisePenalty f)))
  | "107.9",.operator x =>
    let (changeStatus,term) := Parcel.airportTerm x.months1996 x.agreement
    let v := if x.conformsB1Through3AndC then some (Parcel.airportLimit x) else none
    some (.onlyWhen (Parcel.airportApplies x) .outside (.beforeAnyRebuttal changeStatus term v false))
  | _,_ => none

theorem heritage_intervals_disjoint (q : Legacy) :
    ¬(Parcel.preOil q ∧ Parcel.midOil q) := by
  rintro ⟨h,h'⟩
  simp [Parcel.unique_period q h] at h'

theorem term_and_value_limited (x : Airport) :
    (Parcel.airportTerm x.months1996 x.agreement).2 ≤ 240 ∧
    Parcel.airportLimit x ≤ x.factoredBaseAfterPermittedWeightAdjustment :=
   ⟨Parcel.outside_term _ _, Parcel.airport_base x⟩

theorem franchise_maximum (q : Franchise) :
    franchisePenalty q ≤ 5000 ∧ franchisePenalty q ≤ q.otherwise482Penalty := by
  unfold franchisePenalty
  split <;> omega

def airportOperator (what : FlightAgreement) : LeaseTest :=
  .operator ⟨true,true,2025,true,what,250,true,1280000,1240000⟩
def oilRenewal (day : Nat) (protectedTerms : Bool) : LeaseTest :=
  .exemptOwner (Parcel.createdBefore true day protectedTerms)

theorem twenty_sixth_inclusive :
    resolve (leaseValueRule "107.3") (oilRenewal 26 false) = some (.excludedProductionShare 1124000) ∧
    resolve (leaseValueRule "107.3") (oilRenewal 27 false) = some .outside ∧
    resolve (leaseValueRule "107.2") (oilRenewal 27 true) = some (.excludedProductionShare 1124000) :=
  by decide +kernel

theorem special_interest_value (k : String) (x : LeaseTest) (v : LeaseResult) :
    resolve (leaseValueRule k) x=some v ↔ permits (leaseValueRule k) x v :=
  prescribed_effect (leaseValueRule k) x v
end TaxLaw.RealEstateLaw
