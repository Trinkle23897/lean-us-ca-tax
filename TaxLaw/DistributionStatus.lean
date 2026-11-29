import TaxLaw.FuelEnforcement
import TaxLaw.TobaccoAssessment
namespace TaxLaw.Stamped
open SourceReading Procedure Merchants Lean
def untaxed (cigarette earlierTaxLiability paidReturnWithListedClaim : Bool) :=
 !earlierTaxLiability || (!cigarette && paidReturnWithListedClaim)
inductive Event where
 | sale | ownershipUse | retailStockOrMachineForConsumerSale
 | licensedDistributorRetention | other
 deriving Repr,DecidableEq,ToJson,FromJson
def distributes (inState notYetTaxed : Bool) (event : Event) :=
 inState && notYetTaxed && match event with
 | .sale | .ownershipUse | .retailStockOrMachineForConsumerSale => true
 | _ => false
theorem claim_reopens_liability (before paidReturn : Bool) :
 untaxed false before paidReturn = true ↔ before = false ∨ paidReturn = true := by simp [untaxed]
theorem licensed_retention (inState status : Bool) :
 distributes inState status .licensedDistributorRetention=false := by simp [distributes]
def transporter (here unmarkedOrSurtaxUnpaid distributor commonCarrier nonpaid52Controlled : Bool) :=
 here && unmarkedOrSurtaxUnpaid && !(distributor || commonCarrier || nonpaid52Controlled)
def designation_30001 : Article "CA:30001" :=
  ⟨CivicProperty.institution "Cigarette and Tobacco Products Tax Law."⟩
def unpaid_30005 : Article "CA:30005" :=
  ⟨onFacts (fun liabilityArose : Bool => untaxed true liabilityArose false)⟩
def unpaid_30005_5 : Article "CA:30005.5" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (liabilityArose,taxedReturnedClaim) := q
    untaxed false liabilityArose taxedReturnedClaim)⟩
def sale_30006 : Article "CA:30006" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (titleOrPossession,consideration,exchangeOrBarter) := q
    (titleOrPossession && consideration) || exchangeOrBarter)⟩
def distribution_30008 : Article "CA:30008" :=
  ⟨onFacts (fun q : Bool × Bool × Event =>
    let (inCa,notYetTaxed,event) := q
    distributes inCa notYetTaxed event)⟩
def use_30009 : Article "CA:30009" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (incidentToOwnership,saleOrLicensedDistributorRetentionForSale) := q
    incidentToOwnership && !saleOrLicensedDistributorRetentionForSale)⟩
def person_30010 : Article "CA:30010" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (individual,groupListedLegalBodyOrActsAsUnit,stateOrPoliticalSubdivision) := q
    individual || groupListedLegalBodyOrActsAsUnit || stateOrPoliticalSubdivision)⟩
def distributor_30011 : Article "CA:30011" :=
  ⟨onFacts (fun q : Bool × Bool × Date × Nat × Bool =>
    let (cigaretteDistribution,otherTobaccoDistribution,day,secondsAfterMidnight,outOfStateOrderToCaConsumer) := q
    (cigaretteDistribution && (day.stamp>19590701 || (day.stamp==19590701 && secondsAfterMidnight>14400))) || (otherTobaccoDistribution && (day.stamp>19890101 || (day.stamp==19890101 && secondsAfterMidnight≥60))) || outOfStateOrderToCaConsumer)⟩
def dealer_30012 : Article "CA:30012" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (engagedCaSale,distributorLicense,wholesaleLicense) := q
    engagedCaSale && !(distributorLicense || wholesaleLicense))⟩
def transit_30014 : Article "CA:30014" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (here,unmarkedOrSurtaxUnpaid,licensed,commonCarrier,nonpaid52Controlled) := q
    transporter here unmarkedOrSurtaxUnpaid licensed commonCarrier nonpaid52Controlled)⟩
def unit_30015 : Article "CA:30015" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (retailUnit,containsSmallerPackages) := q
    retailUnit && !containsSmallerPackages)⟩
def resale_30016 : Article "CA:30016" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (engagedCaResale,licensedDistributor,dulyMarkedSticks,tax30123And30131PaidProducts) := q
    engagedCaResale && !licensedDistributor && (dulyMarkedSticks || tax30123And30131PaidProducts))⟩
def basis_30017 : Article "CA:30017" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (paid,discount,allowance) := q
    paid+discount+allowance)⟩
def indicia_30018 : Article "CA:30018" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (designApproved,methodApproved,marksPayment30161) := q
    designApproved && methodApproved && marksPayment30161)⟩
def importer_30019 : Article "CA:30019" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (purchasesForUSResale,foreignMade,intendedFirstUsSaleOrDistribution) := q
    purchasesForUSResale && foreignMade && intendedFirstUsSaleOrDistribution)⟩
def presumed_30109 : Article "CA:30109" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (acquiredByDistributor,madeHereOrImported,noLongerHeld,rebutUntaxed,rebutDistribution) := q
    (acquiredByDistributor && !rebutUntaxed,madeHereOrImported && noLongerHeld && !rebutDistribution))⟩
def exemptionClaim_30110 : Article "CA:30110" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (toBoard,prescribedManner) := q
    toBoard && prescribedManner)⟩
def inLieu_30111 : Article "CA:30111" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (otherDistributionPrivilegeTax,ordinarySalesUseDistrictOr37021) := q
    otherDistributionPrivilegeTax && !ordinarySalesUseDistrictOr37021)⟩
end TaxLaw.Stamped
