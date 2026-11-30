import TaxLaw.InfrastructureReceipts
import TaxLaw.UtilityPayments

namespace TaxLaw.NonDomestic
open SourceReading Lean

structure Vessel where
  foreignCountryCorporation : Bool
  homeReciprocity : Bool
  cfcAndRegulatoryOwnershipTest : Bool
  primarilyRegularlyTradedQualifyingMarket : Bool
  otherIndividualOwnershipByValueBP : Nat
  federalDocumentationAndPeriodsSatisfied : Bool
  vehicleRegisteredOrDocumentedInThatCountry : Bool
  equivalentTreatyBasedNationalExemption : Bool
  noSubnationalIncomeTaxOnEquivalentUSCarrier : Bool
  incomeOfOperation : Nat
  internationalPart : Nat
  deriving Repr, ToJson, FromJson

def federalCarrier (x : Vessel) :=
  x.foreignCountryCorporation && x.homeReciprocity && x.federalDocumentationAndPeriodsSatisfied &&
    (x.cfcAndRegulatoryOwnershipTest || x.primarilyRegularlyTradedQualifyingMarket ||
     x.otherIndividualOwnershipByValueBP < 5000)

def californiaCarrier (x : Vessel) := x.foreignCountryCorporation &&
  x.vehicleRegisteredOrDocumentedInThatCountry && x.equivalentTreatyBasedNationalExemption &&
  x.noSubnationalIncomeTaxOnEquivalentUSCarrier

inductive Traffic where
  | shipOrAircraft (v : Vessel)
  | railroad (reciprocity ownedCommonCarrierPayment : Bool) (temporaryExpectedDays receipts : Nat)
  | satellite (foreignGovernmentDesignation usParticipation1962 : Bool) (ownershipOrOperations : Nat)

def traffic : Traffic → Nat
  | .shipOrAircraft v => if federalCarrier v then min v.incomeOfOperation v.internationalPart else 0
  | .railroad r c n amount => if r && c && n ≤ 90 then amount else 0
  | .satellite d u n => if d && u then n else 0

def foreign : Article "US:883" := ⟨direct (fun _ => true) traffic⟩
def exemptShip : Article "CA:24320" := ⟨direct californiaCarrier Vessel.incomeOfOperation⟩
def localCarrier : Article "CA:24321" := ⟨direct californiaCarrier
  (fun x => ("noSubdivisionMayLevyOrCollectTaxOnExemptIncome",x.incomeOfOperation))⟩

theorem treaty_condition (v : Vessel) (no : v.equivalentTreatyBasedNationalExemption = false) :
    californiaCarrier v = false := by simp [californiaCarrier,no]

structure Protection where
  federalIncomeExempt : Nat
  stateIncomeExempt : Nat
  localCollectionForbiddenOnThatStateIncome : Bool
  deriving Repr, ToJson, DecidableEq

def navigation (v : Vessel) : Except String Protection :=
  if v.internationalPart ≤ v.incomeOfOperation && v.otherIndividualOwnershipByValueBP ≤ 10000
    then .ok ⟨traffic (.shipOrAircraft v),if californiaCarrier v then v.incomeOfOperation else 0,
        californiaCarrier v⟩
    else .error "Inconsistent income or ownership"

def carrier (regionalTax : Bool) : Vessel :=
  ⟨true,true,false,false,1200,true,true,true,!regionalTax,100000,100000⟩

structure Entity where
  commercialAnyCountry : Bool
  commercialUnitedStates : Bool
  centralBankOfIssue : Bool
  governmentMaxVoteOrValueBP : Nat
  otherInterestGivingEffectiveControl : Bool

def controlled (e : Entity) :=
  (e.commercialUnitedStates || (e.commercialAnyCountry && !e.centralBankOfIssue)) &&
  (e.governmentMaxVoteOrValueBP ≥ 5000 || e.otherInterestGivingEffectiveControl)

theorem central_bank (x : Entity) (b : x.centralBankOfIssue = true)
    (no : x.commercialUnitedStates = false) : controlled x = false := by simp [controlled,b,no]

inductive Sovereign where
  | internationalOrganization (usSource : Bool)
  | foreignGovernment (domesticSecurityMonetaryInstrumentOrUSDeposit : Bool)
    (directCommercialIncome : Bool) (entitiesReceivingPayingOrDisposedOf : List Entity)
  | other

def exempt : Sovereign → Bool
  | .internationalOrganization fromUS => fromUS
  | .foreignGovernment kind directActivity entities => kind && !directActivity && !entities.any controlled
  | .other => false

def international : Article "US:892" :=
  ⟨direct (fun x : Sovereign × Nat => exempt x.1) (fun x => x.2)⟩
def internationalCA : Article "CA:24327" := ⟨international.rule⟩

structure Legacy where
  domesticBuildingLoan7701AndFSLIC406f : Bool
  received : Nat
  qualifyingAcquisitionOrMerger : Option Nat
  amount : Nat

def assistance : Article "CA:24322" := ⟨direct (fun x : Legacy =>
  x.domesticBuildingLoan7701AndFSLIC406f &&
    (x.received ≤ 19881231 || x.qualifyingAcquisitionOrMerger.any (· ≤ 19881231)))
  (fun x => (x.amount,"noAssetBasisReductionOr24425Denial"))⟩

structure Fixture where
  waterSupplierRebateForCostOfPurchaseOrInstallation : Bool
  meetsA112_19_2 : Bool
  milliGallonsPerFlush : Nat
  amount : Nat

def efficiency : Article "CA:24323" := ⟨direct (fun x : Fixture =>
  x.waterSupplierRebateForCostOfPurchaseOrInstallation && x.meetsA112_19_2 && x.milliGallonsPerFlush ≤ 1600)
  (fun x => ("priceAdjustmentOrRefund",x.amount))⟩

structure Historic where
  year : Nat
  requiredPublicUtility : Bool
  qualifyingNonConnectionAid : Bool
  notInRateBase : Bool
  propertyAlreadyQualifiedFacility : Bool
  timelyDocumentedMotivating1231Spending : Nat
  qualifyingUseBP : Nat
  amount : Nat

def oldConstruction (x : Historic) := x.year ≥ 1977 && x.year < 1992 && x.requiredPublicUtility &&
  x.qualifyingNonConnectionAid && x.notInRateBase &&
  (x.propertyAlreadyQualifiedFacility ||
    (x.timelyDocumentedMotivating1231Spending ≥ x.amount && x.qualifyingUseBP ≥ 8000))

def oldGrant : Article "CA:24324" :=
  ⟨direct oldConstruction (fun x => (x.amount,"zeroBasisNoDeductionNoCredit"))⟩

theorem separate_years (x : Historic) (later : x.year ≥ 1992) :
    oldConstruction x = false := by simp [oldConstruction,Nat.not_lt.mpr later]

/-- Only identical components, after verifying the adopted version. -/
def capital : Article "CA:24325" :=
  ⟨direct (fun x : Nat × Lender.Capital => x.1 ≥ 1992 && x.2.corporation)
    (fun x => Lender.exemptCapital x.2)⟩

def savingPower : Article "CA:24326" := ⟨direct (fun x : Nat × Recovery.Customer =>
  x.1 ≥ 1997 && x.2.sellerOfPowerOrGasToPurchaserOrIndirect && x.2.dwellingInstallReducesUseOrImprovesDemand)
  (fun x => (Recovery.energyRelief x.2,Recovery.energyRelief x.2))⟩

end TaxLaw.NonDomestic
