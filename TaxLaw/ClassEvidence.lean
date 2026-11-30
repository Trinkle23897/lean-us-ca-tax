import TaxLaw.AlternativeRecovery

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)

structure MacrsEvents where
  generalAccountDisposition : Option Nat := none
  changeInStatus : Bool := false
  improvementService : Option Date := none
  transferSection : Nat := 0
  consolidatedTransfer : Bool := false
  adjustedBasisOfTransferor : Nat := 0
  reacquired : Bool := false
  constructedOnLeasedLand : Bool := false
  lessorMade : Bool := false
  irrevocablyAbandonedAtTermination : Bool := false
  retailAllowance110 : Bool := false
  deriving Repr, ToJson, FromJson

def statutoryEquipment (x : RecoveryAsset) : List EstimateLine :=
  let kind := fun k => x.kind==k
  let c := x.technology && (kind .computer || kind .peripheral)
  let t := metTest
  [numbers x.placed.valid x.gds,numbers (x.classLifeMonths>0) x.classLifeMonths,
   t x.technology,t c,t (kind .phoneStation),t (kind .medicalLab && x.patientCareHighTech),
   t c,t c,t (c && kind .computer),t (c && kind .peripheral),t (kind .computer && x.programmableProcessingWithCPU),
   t x.programmableProcessingWithCPU,t x.programmableProcessingWithCPU,t (kind .peripheral && x.controlledByComputer),
   t (x.partOfOtherEquipment || x.officeMachine || x.amusement),t x.partOfOtherEquipment,
   t x.officeMachine,t x.amusement,t x.patientCareHighTech]

def propertyAndTransfer (r : RecoveryElection) (e : MacrsEvents) (basis : Nat) : List EstimateLine :=
  let t := metTest
  let x := r.asset
  let l := r.tenant
  let term := numbers l.useGranted (l.months r.real)
  let svc := numbers (l.useGranted && l.sameDealServiceMonths>0) l.sameDealServiceMonths
  let a := e.improvementService.getD x.placed
  let addition := e.improvementService.isSome && a.valid && x.placed.valid
  let later := if a.stamp>x.placed.stamp then a else x.placed
  let tran := [332,351,361,721,731].contains e.transferSection
  let same := e.consolidatedTransfer || tran
  let disposed := e.lessorMade && e.irrevocablyAbandonedAtTermination
  let utility := fun k => t (r.priceRegulated && r.utility==k)
  [term,numbers l.useGranted (l.renewalMonths+(if r.real then 0 else l.atMarketOnRenewalMonths)),
   svc,svc,svc,numbers l.useGranted l.sameDealSuccessiveMonths,
   numbers (l.useGranted && r.real) l.atMarketOnRenewalMonths,knownDollars e.generalAccountDisposition,
   taxLine e.changeInStatus "Apply change-of-use regulation.",
   t addition,numbers addition ({x with placed:=later}).gds,quarterDate addition later,
   quarterDate addition a,quarterDate addition x.placed,
   baseLine same (min basis e.adjustedBasisOfTransferor),t same,numbers tran e.transferSection,
   t e.consolidatedTransfer,taxLine e.reacquired "Continue previous depreciation.",
   taxLine e.constructedOnLeasedLand "Use §168.",t disposed,t e.lessorMade,t e.irrevocablyAbandonedAtTermination,
   taxLine disposed "Lessor determined to dispose.",taxLine e.retailAllowance110 "Apply §110(b).",
   t r.normal,t (r.sameDepreciationMethod && r.periodForTaxBooks≥r.periodForCost),
   t r.reserveAdjustedOrNoDifference,t r.inconsistentProjectionOrPractice,
   t r.inconsistentProjectionOrPractice,taxLine r.priceRegulated "Use normalization regulations.",
   numbers (r.priceRegulated && !r.normal) r.periodForTaxBooks,t r.priceRegulated,
   utility .electricWaterSewer,utility .localGasSteam,utility .telephoneOrAuthorizedSatellite,
   utility .pipeline,t r.approvedRates,t (x.kind== .research1245),
   taxLine r.applies "Use §§1245(a)(3), 1250(c) definitions."]

def statutoryStructures (x : RecoveryAsset) : List EstimateLine :=
  let kind := fun k => x.kind==k
  let t := metTest
  let s := x.specialStructure
  let livestock := s && kind .livestock
  let hort := s && !livestock
  let space := t (s && x.permittedCareOrMaintenanceSpaceOnly)
  let u := x.contract
  let owns := kind .rentToOwn
  let ag := owns && (ExpenseLaw.optionYears false u).isSome
  let payments := u.regularPayments
  let racing := kind .raceComplex
  let part := fun v => t (x.racing && x.complex==v)
  let pipe := kind .alaskaPipe
  let delivered := fun v => t (kind .gatheringLine && x.firstDelivery==v)
  let meter := kind .meter
  let grid := kind .grid
  let long := x.classLifeMonths==0 || x.classLifeMonths≥192
  [t s,t livestock,t hort,t s,t livestock,t (kind .livestock && x.specialAgriculturalDesignConstructionUse),
   t (kind .livestock && x.housesEquipment),t hort,t (s && kind .greenhouse),t (s && kind .mushrooms),
   space,space,space,space,t (livestock && x.poultry),
   t ag,t (owns && u.heldForTheseContractsByOrdinaryDealer),t (owns && u.tangiblePersonalTypicallyHomeUse),
   t ag,t (owns && u.titledAsOwnershipOption),
   t (owns && ExpenseLaw.paymentTerms u.weeklyInsteadOfMonthly payments),
   t (owns && u.dealerKeepsTitleUntilPaidOrEarlyPurchase),
   numbers (owns && u.specifiesStartAndMaximum && payments.length≤(if u.weeklyInsteadOfMonthly then 156 else 36))
     payments.length,t (owns && u.aggregateGenerallyExceedsRetailAndInterest),
   installmentLine (owns && payments.sum≤1000000) payments.sum,
   t (owns && u.endOfPeriodRightToReturnInOrderFreeOfFurtherObligationWithoutRefund),
   t (owns && u.noDispositionByCustomerBeforePaid),
   t x.racing,t (racing && x.onPermanentSite),numbers (racing && x.paidPublicRacesIn36Months>0)
     x.paidPublicRacesIn36Months,t (x.racing && x.commonOwnershipWithTrack),part .ancillary,
   part .supportFacility,part .appurtenance,t (racing && x.complex== .transportAdminHotelWarehouse),
   t (racing && x.placed.year>2025),
   t (pipe && x.specialPeriods.isSome),numbers (pipe && x.pipe.dailyBTU>500000000000) x.pipe.dailyBTU,
   t (pipe && (x.placed.year≥2014 || x.pipe.elect2014)),t (pipe && x.placed.year≥2014),
   t (pipe && x.placed.year<2014 && x.pipe.elect2014),
   t (pipe && x.pipe.alaskaGasSystemOrAppurtenance && !x.pipe.gasProcessingPlant),
   t x.gathering,t (kind .gatheringLine && x.fercGathering),
   t (kind .gatheringLine && x.firstDelivery != .none),delivered .processing,delivered .interstate,
   delivered .intrastate,delivered .distributorOrConsumer,
   t (meter && x.smart),t (meter && x.energyProvider),t (meter && long),t (meter && x.meterFeatures),
   numbers (meter && x.segmentsPerDay≥24) x.segmentsPerDay,t (meter && x.exchangeDemandResponse),
   t (meter && x.deliversCustomerData),t (meter && x.netMetering),
   t (grid && x.smart),t (grid && x.distributionGridManagement && x.energyProvider),t (grid && long),
   t (grid && x.gridFeatures),t (grid && x.collectsGridData),t (grid && x.realtimeTwoWay),
   t (grid && x.realtimeAnalysis)]

theorem recovery_definition_order (r : RecoveryElection) (e : MacrsEvents) (b : Nat) :
    (r.asset.classification).length=58 ∧ (r.systemLines b).length=153 ∧
    (statutoryEquipment r.asset).length=19 ∧ (propertyAndTransfer r e b).length=40 ∧
    (statutoryStructures r.asset).length=64 ∧ (r.reservationLines false).length=26 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end TaxLaw.IncomeDeductionsLaw
