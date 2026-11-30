import TaxLaw.MarketLimitsOnCost
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive PublicUseFinding where
  | localHousingHead | authorizedHousingAgency | countyCounsel | countyHousingHead
  | cityAttorney | cityHousingHead | none
  deriving Repr, DecidableEq, ToJson, FromJson
structure AssistedHome where
  nonprofit501c3 : Bool
  exemption214_15LowIncomeNoInterest : Bool
  ownerOccupancyAffordable50052_5 : Bool
  term : Nat
  trustDeedWithoutValueUntilBreach : Bool
  localHousingAgencyExists : Bool
  publicPurpose : PublicUseFinding
  recorded : Bool
  providedToAssessor : Bool
  atPurchase : Bool
  rebutted : Bool
  deriving Repr, ToJson, FromJson
def charityFinding (p : AssistedHome) :=
  if p.localHousingAgencyExists then p.publicPurpose == .localHousingHead || p.publicPurpose == .authorizedHousingAgency
  else p.publicPurpose == .cityAttorney || p.publicPurpose == .countyCounsel
def charitableSale (p : AssistedHome) :=
  p.nonprofit501c3 && p.exemption214_15LowIncomeNoInterest && p.ownerOccupancyAffordable50052_5 &&
    p.term≥30 && p.trustDeedWithoutValueUntilBreach && charityFinding p && p.recorded && p.providedToAssessor
inductive OccupiedAs where
  | individual | cooperativeMemberOccupantOrResidentShareholder (limitedEquity817 : Bool)
  | rental | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure AffordableUnit where
  occupant : OccupiedAs
  lowOrModerate50093 : Bool
  principal : Bool
  resaleOnlyQualifiedPrincipal : Bool
  affordableFormula : Bool
  preservationPurchaseOption : Bool
  groundOwnedByTrustOrSubsidiary : Bool
  leaseForConvenientUse : Bool
  renewable : Bool
  termYears : Nat
  otherCommonInterestLand : Bool
  covenantRecorded : Bool
  deriving Repr, ToJson, FromJson
def qualifiedOccupier (p : AffordableUnit) :=
  p.lowOrModerate50093 && (p.occupant == .individual || p.occupant == .cooperativeMemberOccupantOrResidentShareholder true)
def groundLease99 (p : AffordableUnit) :=
  p.groundOwnedByTrustOrSubsidiary && p.leaseForConvenientUse && p.renewable && p.termYears==99
def preservesAffordability (p : AffordableUnit) :=
  p.resaleOnlyQualifiedPrincipal && p.affordableFormula && p.preservationPurchaseOption
def qualifiedSaleOrLease (p : AffordableUnit) :=
  (qualifiedOccupier p && p.principal) || (p.occupant == .rental && p.lowOrModerate50093)
def tenurePermitted (p : AffordableUnit) :=
  if p.occupant == .rental then true
  else if p.groundOwnedByTrustOrSubsidiary then groundLease99 p
  else p.otherCommonInterestLand && p.covenantRecorded && p.termYears≥99 && preservesAffordability p
structure RestrictedTrustSale where
  trustExempt501c3 : Bool
  permanentAffordableResidencesPrimary : Bool
  unit : AffordableUnit
  otherUnits : List AffordableUnit
  trustOrSolelyManagedWhollyOwnedSubsidiary : Bool
  publicInterestFinding : PublicUseFinding
  recorded : Bool
  provided : Bool
  lien : Date
  salePrice : Nat
  unreflectedLandProvedByPreponderance : Option Nat
  deriving Repr, ToJson, FromJson
def trustUnits (x : RestrictedTrustSale) := x.unit::x.otherUnits
def landTrustPurpose (x : RestrictedTrustSale) :=
  x.trustExempt501c3 && x.permanentAffordableResidencesPrimary &&
    (trustUnits x).all qualifiedSaleOrLease && (trustUnits x).all tenurePermitted
def ownerGroundRight (x : RestrictedTrustSale) :=
  landTrustPurpose x && x.trustOrSolelyManagedWhollyOwnedSubsidiary &&
    qualifiedOccupier x.unit && x.unit.principal && groundLease99 x.unit
def trustFinding (k : PublicUseFinding) := k != .none && k != .authorizedHousingAgency
def affordableGroundContract (x : RestrictedTrustSale) :=
  ownerGroundRight x && preservesAffordability x.unit && trustFinding x.publicInterestFinding && x.recorded && x.provided
structure LandUseValue where
  zoning : Bool
  governmentContractRecordedOutside422Series : Bool
  concurrentPermits : Bool
  coastalProgram : Bool
  certifiedProtectionProgram : Bool
  statutoryEnvironment : Bool
  hazardous25226 : Bool
  recorded815_1 : Bool
  recordedGreenway816_52 : Bool
  publicGrantee : Bool
  nonprofitGrantee501c3 : Bool
  landProtectionPrimary : Bool
  greenwayDevelopmentProtectionPrimary : Bool
  solar51190 : Bool
  assisted : AssistedHome
  trust : RestrictedTrustSale
  comparable : CountyMarket.Sale
  similarPermissibleUses : Bool
  similarPhysicalAttributes : Bool
  sufficientAccurateSales : Bool
  localHistoryOrPriceEvidence : Bool
  fixedExpiry : Bool
  noRenewalOpportunityOrLikelihood : Bool
  necessaryPartyWillExpire : Bool
  deriving Repr, ToJson, FromJson
def conservationRecorded (x : LandUseValue) :=
  x.recorded815_1 && (x.publicGrantee || (x.nonprofitGrantee501c3 && x.landProtectionPrimary))
def greenwayRecorded (x : LandUseValue) :=
  x.recordedGreenway816_52 && (x.publicGrantee || (x.nonprofitGrantee501c3 && x.greenwayDevelopmentProtectionPrimary))
def restrictionPresent (x : LandUseValue) :=
  x.comparable.enforceableRestriction || x.zoning || x.governmentContractRecordedOutside422Series || x.concurrentPermits ||
    x.coastalProgram || x.certifiedProtectionProgram || x.statutoryEnvironment || x.hazardous25226 ||
    conservationRecorded x || greenwayRecorded x || x.solar51190 || charitableSale x.assisted || affordableGroundContract x.trust
def landRestrictionsRows (src : String) (x : LandUseValue) : Plan RegionalEffect :=
  let p := x.assisted
  let charity := charitableSale p
  let t := x.trust
  let u := t.unit
  let contract := affordableGroundContract t
  let official := t.publicInterestFinding
  let restricted := restrictionPresent x
  let c := {x.comparable with enforceableRestriction := restricted}
  let presumed := restricted && !c.permanenceRebutted
  let mayEnd := x.noRenewalOpportunityOrLikelihood || x.necessaryPartyWillExpire
  let comparable := x.similarPermissibleUses && x.similarPhysicalAttributes
  let representative := comparable && x.sufficientAccurateSales
  let natural := restricted && c.permanenceRebutted && c.remainingLifeAndMaterialEffect &&
    c.equivalentNaturalLimitsOnComparable && representative
  let yes := parcelTest
  ⟨src,[regionalRow restricted "Consider effect of enforceable limitations, including unlisted ones.",
    yes x.zoning,yes x.governmentContractRecordedOutside422Series,yes x.concurrentPermits,yes x.coastalProgram,
    yes x.certifiedProtectionProgram,yes x.statutoryEnvironment,yes x.hazardous25226,yes (conservationRecorded x),
    yes (greenwayRecorded x),yes x.solar51190,
    yes charity,yes (p.nonprofit501c3 && p.exemption214_15LowIncomeNoInterest),yes (p.term≥30 && p.ownerOccupancyAffordable50052_5),
    yes p.trustDeedWithoutValueUntilBreach,yes (charityFinding p),yes (p.recorded && p.providedToAssessor),
    regionalRow (charity && p.atPurchase && !p.rebutted) "Presumptively exclude compliance trust deed.",
    yes contract,yes (ownerGroundRight t),yes (preservesAffordability u && groundLease99 u),
    yes (trustFinding official),yes (official == .localHousingHead),yes (official == .countyCounsel),
    yes (official == .countyHousingHead),yes (official == .cityAttorney),yes (official == .cityHousingHead),
    yes (t.recorded && t.provided),regionalRow contract "Price covers unit and leased land except portion proved absent by assessor." ++
      regionalAmount contract (t.salePrice+t.unreflectedLandProvedByPreponderance.getD 0),
    regionalRow (contract && t.lien.stamp>20160927) "Apply base correction and decline for restrictions.",
    regionalRow true "Defined terms for qualifying ground lease.",
    yes (preservesAffordability u && groundLease99 u),yes u.resaleOnlyQualifiedPrincipal,yes u.affordableFormula,
    yes u.preservationPurchaseOption,yes (groundLease99 u),
    yes (landTrustPurpose t),yes t.permanentAffordableResidencesPrimary,
    yes ((trustUnits t).all qualifiedSaleOrLease),yes ((trustUnits t).all tenurePermitted),
    yes (u.occupant == .cooperativeMemberOccupantOrResidentShareholder true),yes u.lowOrModerate50093,yes (qualifiedOccupier u),
    regionalRow presumed "Presume continued limitation and value reflecting permissible uses.",
    regionalRow (restricted && x.localHistoryOrPriceEvidence) "Weigh restriction history and price comparisons." ++
      regionalRow (restricted && x.fixedExpiry && !mayEnd) "Expiry alone inconclusive.",
    regionalRow (presumed && !CountyMarket.restrictionTest c) "Exclude dissimilarly restricted comparables.",
    regionalRow natural "May also use representative unrestricted sales with equivalent natural limits.",
    regionalRow true "Use legally comparable representative sales.",yes comparable,yes representative,
    regionalRow restricted "Respect unavailable uses, planning policy and 401 value floor. May use similarly restricted representative sales."]⟩
def cooperativeTitle : AffordableUnit :=
  ⟨.cooperativeMemberOccupantOrResidentShareholder true,true,true,true,true,true,true,true,true,99,false,false⟩
def trustHome : RestrictedTrustSale :=
  ⟨true,true,cooperativeTitle,[],true,.countyHousingHead,true,true,⟨2025,1,1⟩,24000000,some 2000000⟩
def charitableHousing : AssistedHome := ⟨true,true,true,30,true,false,.countyCounsel,true,true,true,false⟩
def sharedHousing : LandUseValue :=
  ⟨true,false,false,false,false,false,false,false,false,false,false,false,false,false,
    {charitableHousing with exemption214_15LowIncomeNoInterest := false},trustHome,
    (CountyMarket.units 90 false).alternativeSale,true,true,true,false,true,false,false⟩
theorem housing_term_and_tenants :
    charitableSale charitableHousing = true ∧ charitableSale {charitableHousing with term := 29} = false ∧
    affordableGroundContract trustHome = true ∧
    affordableGroundContract {trustHome with otherUnits := [{cooperativeTitle with lowOrModerate50093 := false}]} = false ∧
    tenurePermitted {cooperativeTitle with
      groundOwnedByTrustOrSubsidiary := false, otherCommonInterestLand := true, covenantRecorded := true} = true := by decide +kernel
end TaxLaw.StateProcedureLaw
