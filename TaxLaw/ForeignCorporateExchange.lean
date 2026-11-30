import TaxLaw.DividendDeductionScreens
import TaxLaw.OutboundExchange

namespace TaxLaw.CorporateEarningsLaw
open Lean

inductive Transaction367 where
  | liquidation332 | formation351 | exchange354 | distribution355 | distribution356 | exchange356
  | exchange361ab | other361 | contribution | outside
  deriving Repr, FromJson, ToJson, DecidableEq
def spinDistribution (t : Transaction367) :=
  t == .distribution355 || t == .distribution356
def listed367a : Transaction367 → Bool
  | .distribution355 | .contribution | .outside => false
  | _ => true
def intangibleExchange (t : Transaction367) :=
  t == .formation351 || t == .exchange361ab || t == .other361

-- A candidate controlling coalition of domestic corporations, immediately
-- before the exchange. Each entry is the §1504 group ID of one domestic
-- member. The voting and nonvoting percentages count distinct shares.
structure DomesticControllers where
  affiliatedGroupIDs : List Nat
  votesBP : Nat
  nonvotesByClassBP : List Nat
  adjustmentsElectionAndConditionsSatisfied : Bool
  deriving Repr, FromJson, ToJson
def control361 (c : DomesticControllers) :=
  !c.affiliatedGroupIDs.isEmpty && c.affiliatedGroupIDs.eraseDups.length ≤ 5 &&
    c.votesBP ≤ 10000 && c.nonvotesByClassBP.all (· ≤ 10000) &&
    Reorg.controls c.votesBP c.nonvotesByClassBP && c.adjustmentsElectionAndConditionsSatisfied
def fiveDomesticGroups : DomesticControllers := ⟨[1,2,3,4,5,5],8000,[8000,9000],true⟩
theorem affiliated_count :
    control361 fiveDomesticGroups ∧
    ¬control361 {fiveDomesticGroups with affiliatedGroupIDs := [1,2,3,4,5,6]} ∧
    ¬control361 {fiveDomesticGroups with nonvotesByClassBP := [7999,9000]} :=
  by decide +kernel

inductive TransferAsset where
  | tangible | petroleumWorkingInterest | eligibleFinancialInterest
  | inventory | unrecognizedReceivable | currency988 | excludedLease | other
  | foreignPartySecurity
  | patent | creativeWork | mark | license | methodOrInformation | goodwillOrWorkforce | otherIntangible
  deriving Repr, FromJson, ToJson, DecidableEq
def intangible367 : TransferAsset → Bool
  | .patent | .creativeWork | .mark | .license | .methodOrInformation
  | .goodwillOrWorkforce | .otherIntangible => true
  | _ => false
def oldEligible : TransferAsset → Bool
  | .tangible | .petroleumWorkingInterest | .eligibleFinancialInterest => true
  | _ => false
inductive ValueMethod where
  | ordinary | aggregate | realisticAlternatives
  deriving Repr, FromJson, ToJson, DecidableEq
structure DeemedSale where
  withinUsefulLife : Bool := false
  includedThisYearForUse : Nat := 0
  dispositionDirectOrIndirect : Bool := false
  amountAtDisposition : Nat := 0
  commensurateValueMethodRequired : ValueMethod := .ordinary
  valuationEstablished : Bool := false
  deriving Repr, FromJson, ToJson
-- The disposition amount includes any accelerated amount but excludes
-- payments properly attributable to use before disposition this year.
def useIncome (d : DeemedSale) := if d.withinUsefulLife then d.includedThisYearForUse else 0
def atDisposition (d : DeemedSale) := if d.dispositionDirectOrIndirect then d.amountAtDisposition else 0
def intangibleIncome (d : DeemedSale) := useIncome d + atDisposition d

structure ExchangeAdjustments where
  corporationStatusDeniedByRegulation : Bool := false
  currentGain : Nat := 0
  currentDividend : Nat := 0
  deferredInclusion : Nat := 0
  earningsChange : Int := 0
  securityBasisChange : Int := 0
  assetBasisChange : Int := 0
  deriving Repr, FromJson, ToJson
inductive TransferRecipient where
  | foreignCompany | partnership | other
  deriving Repr, FromJson, ToJson, DecidableEq

-- One property. For a transferred interest in a partnership enter one
-- underlying lot at a time when look-through applies. Enter regulatory
-- amounts and any special basis adjustment for this transferor's share.
-- For a transfer containing §988 property, require that other §988 lots
-- do not reduce the gain entered here. Confirm the amount left taxable
-- after former branch-loss, depreciation and other recapture provisions.
structure OutboundLot where
  event : Transaction367
  recipient : TransferRecipient
  usPerson : Bool
  foreignCorporateParty : Bool
  propertyTransferred : Bool
  asset : TransferAsset
  market : Nat
  adjustedBasis : Nat
  partnershipShareBP : Option Nat := none
  specialPartnerAdjustment : Int := 0
  postContributionVotes318 : Nat := 0
  deemedExchangeMeets351 : Bool := false
  paymentSubjectTo367f : Bool := false
  controllers : Option DomesticControllers := none
  regulatoryStockException : Bool := false
  designatedByRegulation : Bool := false
  usedInActiveBusinessAbroad : Bool := false
  stateReportingAndSpecialRulesMet : Bool := false
  stateResidualAfterActiveException : Nat := 0
  intangibleExceptionByRegulation : Bool := false
  intangiblePartnershipRegulationApplies : Bool := false
  payments : DeemedSale := {}
  securitiesSaleByUSPerson : Bool := false
  adjustments : Option ExchangeAdjustments := none
  domesticDistributionToNonUSPerson : Bool := false
  regulatoryDistributionGain : Nat := 0
  liquidationToForeign80PercentHolder : Bool := false
  liquidationReliefByRegulation : Bool := false
  partiesValuationsAndRegulationsVerified : Bool
  deriving Repr, FromJson, ToJson

def toForeign (x : OutboundLot) := x.recipient == .foreignCompany && x.propertyTransferred
def deemedShares367 (x : OutboundLot) :=
  toForeign x && x.event == .contribution && x.postContributionVotes318 ≥ 8000
def form367 (x : OutboundLot) :=
  if deemedShares367 x && x.deemedExchangeMeets351 then Transaction367.formation351 else x.event
def ordinaryTransfer (x : OutboundLot) := x.usPerson && toForeign x && listed367a (form367 x)
def toPartnership367d (x : OutboundLot) :=
  x.usPerson && x.propertyTransferred && x.recipient == .partnership &&
    intangible367 x.asset && x.intangiblePartnershipRegulationApplies
def royaltyTransfer (x : OutboundLot) :=
  (ordinaryTransfer x && intangibleExchange (form367 x) && intangible367 x.asset &&
    !x.intangibleExceptionByRegulation) || toPartnership367d x
def shareOfLot (x : OutboundLot) (amount : Nat) :=
  DRD.ratio (x.partnershipShareBP.getD 10000) 10000 amount
def lotBasis (x : OutboundLot) : Int := shareOfLot x x.adjustedBasis + x.specialPartnerAdjustment
def allowed361 (x : OutboundLot) :=
  x.event != .exchange361ab || x.controllers.any control361
def localActive (x : OutboundLot) :=
  oldEligible x.asset && x.usedInActiveBusinessAbroad && x.stateReportingAndSpecialRulesMet && allowed361 x
def transferClass (x : OutboundLot) : Reorg.TransferClass :=
  if royaltyTransfer x then .deemedRoyalty351or361 (intangibleIncome x.payments)
  else if x.designatedByRegulation then .regulatoryException
  else if x.asset == .foreignPartySecurity then
    .foreignPartyStock x.regulatoryStockException (allowed361 x)
  else .tangible (localActive x) x.stateResidualAfterActiveException
def transferFor367 (x : OutboundLot) : Reorg.ForeignTransfer :=
  ⟨x.usPerson && toForeign x,listed367a (form367 x),none,x.event == .exchange361ab,
   transferClass x,shareOfLot x x.market,(lotBasis x).toNat⟩
def gainOrRoyalty (x : OutboundLot) (state : Bool) :=
  if ordinaryTransfer x || toPartnership367d x then Reorg.gains state (transferFor367 x) else (0,0)
def otherForeignExchange (x : OutboundLot) :=
  x.foreignCorporateParty && (listed367a (form367 x) || spinDistribution x.event) && !ordinaryTransfer x
def permittedLot (x : OutboundLot) :=
  x.partiesValuationsAndRegulationsVerified && x.postContributionVotes318 ≤ 10000 &&
    x.partnershipShareBP.all (fun p => p ≤ 10000 && p > 0 && ordinaryTransfer x) &&
    (x.partnershipShareBP.isSome || x.specialPartnerAdjustment == 0) &&
    lotBasis x ≥ 0 && (!royaltyTransfer x || x.payments.valuationEstablished) &&
    x.stateResidualAfterActiveException ≤ (transferFor367 x).market - (transferFor367 x).basis

def factoryAbroad : OutboundLot :=
  {event := .formation351,recipient := .foreignCompany,usPerson := true,foreignCorporateParty := true,
   propertyTransferred := true,asset := .tangible,market := 1250000,adjustedBasis := 1050000,
   usedInActiveBusinessAbroad := true,stateReportingAndSpecialRulesMet := true,
   partiesValuationsAndRegulationsVerified := true}
def patentAbroad : OutboundLot :=
  {factoryAbroad with asset := .patent,payments := ⟨true,8000,true,25000,.aggregate,true⟩}
theorem intangible_replaces_gain (x : OutboundLot) (a : ordinaryTransfer x) (b : royaltyTransfer x) :
    gainOrRoyalty x false = (0,intangibleIncome x.payments) := by
  simp [gainOrRoyalty,a,transferFor367,transferClass,b,Reorg.gains]
theorem active_inventory_and_license :
    gainOrRoyalty factoryAbroad false = (200000,0) ∧ gainOrRoyalty factoryAbroad true = (0,0) ∧
    gainOrRoyalty {factoryAbroad with asset := .inventory} true = (200000,0) ∧
    gainOrRoyalty patentAbroad false = (0,33000) ∧
    gainOrRoyalty {factoryAbroad with partnershipShareBP := some 2500,specialPartnerAdjustment := 5000}
      false = (45000,0) := by decide +kernel

def foreignStock361 (c : Option DomesticControllers) :=
  {factoryAbroad with
   event := .exchange361ab, asset := .foreignPartySecurity, controllers := c, regulatoryStockException := true}
theorem exception_depends_on_coalition :
    gainOrRoyalty (foreignStock361 none) false = (200000,0) ∧
    gainOrRoyalty (foreignStock361 (some fiveDomesticGroups)) false = (0,0) ∧
    ¬deemedShares367 {factoryAbroad with event := .contribution,postContributionVotes318 := 7999} ∧
    deemedShares367 {factoryAbroad with event := .contribution,postContributionVotes318 := 8000} :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
