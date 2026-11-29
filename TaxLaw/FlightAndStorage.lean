import TaxLaw.RackLiability
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
def initialStock (snapshot day : Nat) (qualifiedOwner stored untaxedThen wouldNow : Bool) (gallons : Nat) :=
 if day==snapshot && qualifiedOwner && stored && untaxedThen && wouldNow then 180*gallons else 0
def stock (snapshot rate day : Nat) (qualifiedDealerTitle storedForSaleTaxPaid : Bool) (gallons : Nat) :=
 if day==snapshot && qualifiedDealerTitle && storedForSaleTaxPaid && gallons ≥ 1000 then rate*gallons else 0
theorem not_recurring (snapshot rate yearDay : Nat) (owner stored : Bool) (amount : Nat)
 (h : snapshot ≠ yearDay) : stock snapshot rate yearDay owner stored amount = 0 := by
 simp [stock, Ne.symm h]
theorem all_thousand (snapshot rate : Nat) :
 stock snapshot rate snapshot true true 1000 = rate*1000 := by simp [stock]
structure JetUser where
 propelsAircraftHere : Bool
 certificatedCommonCarrierForHire : Bool
 aircraftConstructionModificationMaintenanceBusiness : Bool
 usArmedForces : Bool
def user (u : JetUser) :=
 u.propelsAircraftHere && !(u.certificatedCommonCarrierForHire ||
   u.aircraftConstructionModificationMaintenanceBusiness || u.usArmedForces)
def jet (u : JetUser) (dealerOrDeemedSale : Bool) (gallons : Nat) :=
 if user u && dealerOrDeemedSale then 2*gallons else 0
theorem common_carrier (u : JetUser) (d : Bool) (g : Nat) (h : u.certificatedCommonCarrierForHire) :
 jet u d g = 0 := by simp [jet,user,h]
def initial_7361 : Article "CA:7361" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool × Bool × Nat =>
    let (day,coveredOwnerAndProduct,stored,notTaxed,wouldBe,gallons) := q
    initialStock 20020101 day.stamp coveredOwnerAndProduct stored notTaxed wouldBe gallons)⟩
def initial_60050_1 : Article "CA:60050.1" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool × Bool × Nat =>
    let (day,coveredOwnerAndProduct,stored,notTaxed,wouldBe,gallons) := q
    initialStock 19950701 day.stamp coveredOwnerAndProduct stored notTaxed wouldBe gallons)⟩
def summer2010_7361_1 : Article "CA:7361.1" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool × Nat =>
    let (day,covered,stored,avgas,gallons) := q
    stock 20100701 173 day.stamp (covered && !avgas) stored gallons)⟩
def autumnGas_7361_2 : Article "CA:7361.2" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Nat × Nat =>
    let (day,covered,stored,boardDifferenceMills,gallons) := q
    stock 20171101 boardDifferenceMills day.stamp covered stored gallons)⟩
def autumnDiesel_60050_2 : Article "CA:60050.2" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Nat =>
    let (day,covered,stored,gallons) := q
    stock 20171101 200 day.stamp covered stored gallons)⟩
def context_7385 : Article "CA:7385" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (inChapter,contrary) := q
    inChapter && !contrary)⟩
def context_60110 : Article "CA:60110" :=
  ⟨context_7385.rule⟩
def aircraft_7303 : Article "CA:7303" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (poweredDesignedForAir,statutoryExclusion) := q
    poweredDesignedForAir && !statutoryExclusion)⟩
def aircraft_7386 : Article "CA:7386" :=
  ⟨aircraft_7303.rule⟩
def jetFuel_7387 : Article "CA:7387" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (inflammableLiquid,jetOrTurbineAircraftPropulsion) := q
    inflammableLiquid && jetOrTurbineAircraftPropulsion)⟩
def jetDealer_7388 : Article "CA:7388" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (soldToUser,hereToTank,hereToFacilityForWithdrawal) := q
    soldToUser && (hereToTank || hereToFacilityForWithdrawal))⟩
def jetUser_7389 : Article "CA:7389" :=
  ⟨onFacts user⟩
def jetTank_7390 : Article "CA:7390" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (aircraftReceptacle,suppliesPropulsion) := q
    aircraftReceptacle && suppliesPropulsion)⟩
def jetUse_7391 : Article "CA:7391" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (here,fueledAircraftTank) := q
    here && fueledAircraftTank)⟩
def dealerTax_7392 : Article "CA:7392" :=
  ⟨onFacts (fun q : JetUser × Bool × Nat =>
    let (u,dealerSaleOrOwnUse,gallons) := q
    jet u dealerSaleOrOwnUse gallons)⟩
def reportAviation_7393 : Article "CA:7393" :=
  ⟨ExciseAssessment.monthlySupplier_7651.rule⟩
def changed_7394 : Article "CA:7394" :=
  ⟨onFacts (fun q : JetUser × Bool × Nat × Date =>
    let (u,writtenExemption,gallons,day) := q
    (day,jet u writtenExemption gallons))⟩
def permitFirst_7395 : Article "CA:7395" :=
  ⟨onFacts (fun seeksDealerStatus : Bool => (seeksDealerStatus,"Board may require Chapter 4 bond"))⟩
def issue_7396 : Article "CA:7396" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (application,requiredBondPosted) := q
    application && requiredBondPosted)⟩
def extendAdministration_7397 : Article "CA:7397" :=
  ⟨onFacts (fun consistentWithChapter : Bool => consistentWithChapter)⟩
def extendAdministration_60128 : Article "CA:60128" :=
  ⟨extendAdministration_7397.rule⟩
def toAeronautics_7398 : Article "CA:7398" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (revenue,lawfulRefunds) := q
    revenue-lawfulRefunds)⟩
end TaxLaw.FuelSale
