import TaxLaw.AssetsAcrossBuyers
import TaxLaw.SpecialSales

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Disposition
local instance encodeQuarters1062 : ToJson (Fin 5) := ⟨fun n => toJson n.val⟩
local instance decodeQuarters1062 : FromJson (Fin 5) where
  fromJson? j := do
    let n : Nat ← fromJson? j
    if h : n < 5 then return ⟨n,h⟩ else throw "Expected 0 to 4 annual installments."
namespace SaleInstances
deriving instance Repr, ToJson, FromJson for Carry, FarmSale, FarmEvent, Appointee, Authority, Replacement1043, ExitSale
end SaleInstances

inductive Seller1043
  | officer | attributedSpouseOrChild | trusteeForOfficer | trusteeForAttributedFamily | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Divestiture where
  sale : ExitSale
  seller : Seller1043
  selectedPurchase : Nat
  deriving Repr, ToJson, FromJson

namespace Divestiture
def lines (x : Divestiture) : List EstimateLine :=
  let s := x.sale
  let eligible := x.seller != .other && s.sellerSelfAttributedFamilyOrQualifiedTrustee && s.office != .specialOrOther
  let officer := x.seller== .trusteeForOfficer
  let family := x.seller== .trusteeForAttributedFamily
  let ok := eligible && certified s
  let c := exitTerms s
  let p := s.purchasesInOrder[x.selectedPurchase]?
  let reduction := c.2[x.selectedPurchase]?.getD 0
  let certificate := certified {s with sellerSelfAttributedFamilyOrQualifiedTrustee:=true,pursuantToCertificateAndElection:=true}
  let t := metTest
  [baseLine ok c.1,t eligible,t eligible,t (eligible && x.seller== .officer),
   t (eligible && x.seller== .attributedSpouseOrChild),t certificate,
   t s.writtenIdentifiesSpecificAssetAndConflictOrConfirmationCondition,
   t ((s.office== .executive && s.issuer== .presidentOrOGE) || (s.office== .judicialSectionB6 && s.issuer== .judicialConferenceOrDesignee)),
   t s.writtenIdentifiesSpecificAssetAndConflictOrConfirmationCondition,
   t (p.any (·.eligibleUSDebtOrApprovedDiversifiedFund)),t (p.any (·.costBasisButFor1043)),
   t (eligible && (officer || family)),t (eligible && officer),t (eligible && family),
   t (s.office== .judicialSectionB6),baseLine (ok && p.isSome) reduction]
end Divestiture

structure InterestGains where
  -- Net amounts aggregate the owner's APIs after asset exclusions and lookthrough.
  facts : Carry
  developing : Bool
  selectedAssetSpecified : Bool
  secretaryExcludesSelectedNonportfolioAsset : Bool
  taxed83Interest : Bool
  investorHoldsNonAPI : Bool
  investorAndRelatedNeverActive : Bool
  deriving Repr, ToJson, FromJson

namespace InterestGains
def converted (x : InterestGains) : Nat :=
  if carried x.facts then (carryTerms x.facts).1 + (carryTerms x.facts).2 else 0
def lines (x : InterestGains) : List EstimateLine :=
  let c := x.facts
  let ok := carried c
  let activity := c.investsDisposesIdentifiesOrDevelopsSpecifiedAssets
  let capital := c.capitalCommensurateWithContributionOrTaxed83
  let sale := connectedTransfer c
  let t := metTest
  let b := baseLine ok
  [t ok,b c.netLongOneYearRule,b c.netLongThreeYearRule,b (carryTerms c).1,
   t x.secretaryExcludesSelectedNonportfolioAsset,t ok,t ok,t (activity && c.regularContinuousSubstantial && c.raisesOrReturnsCapital),
   t c.raisesOrReturnsCapital,t activity,t (activity && !x.developing),t (activity && x.developing),
   t x.selectedAssetSpecified,t (capital || c.eligibleCorporateHolder),t c.eligibleCorporateHolder,t capital,
   t (capital && !x.taxed83Interest),t (capital && x.taxed83Interest),
   t (x.investorHoldsNonAPI && x.investorAndRelatedNeverActive),t x.investorHoldsNonAPI,t x.investorAndRelatedNeverActive,
   baseLine (ok && sale) (carryTerms c).2,baseLine (ok && sale) c.allocableGainAssetsAtMostThreeYears,
   baseLine (ok && sale) c.transferAlreadyShort,t sale,t c.family318,t (c.commonServiceCalendarYearsAgo.any (·≤3)),
   taxLine ok "Report the one- and three-year amounts.",taxLine ok "Apply the regulatory holding-period rules."]
end InterestGains

structure FarmInstallment where
  sale : FarmSale
  -- Regular liabilities before the eligible credits in each counterfactual.
  regularWith : Nat
  creditsABDWith : Nat
  regularWithout : Nat
  creditsABDWithout : Nat
  partnershipOrSCorp : Bool
  ownerThroughEntity : Bool
  tenant : Bool
  quartersPaid : Fin 5
  event : FarmEvent
  deriving Repr, ToJson, FromJson

namespace FarmInstallment
def adjusted (x : FarmInstallment) : FarmSale :=
  { x.sale with netRegularWith:=x.regularWith-x.creditsABDWith, netRegularExcludingGain:=x.regularWithout-x.creditsABDWithout }
def liability (x : FarmInstallment) := x.adjusted.netRegularWith-x.adjusted.netRegularExcludingGain
def terms (x : FarmInstallment) : Option Payment :=
  if eligibleFarm x.sale && (!x.partnershipOrSCorp || x.ownerThroughEntity)
  then some (payment x.adjusted x.event) else none

def lines (x : FarmInstallment) : List EstimateLine :=
  let s := x.adjusted
  let e := x.terms
  let ok := e.isSome
  let balance := fun k => fractionLine (ok && k) (x.liability*(4-x.quartersPaid.val)) 4
  let entityAction := match e with
    | some .eventDay => some "Pay on the event date."
    | some .dayBeforePetition => some "Pay the day before petition."
    | some .buyerAssumes => some "Buyer assumes remaining installments."
    | _ => none
  let entity := taxLine entityAction.isSome (entityAction.getD "") ++ balance entityAction.isSome
  let billed := match e with
    | some (.deficiencyQuarters now later) => some (now,later)
    | _ => none
  let (now,later) := billed.getD (0,0)
  let deficiency := taxLine (e==some .noInstallmentRelief) "Deficiency receives no installment relief."
    ++ taxLine billed.isSome "Pay on demand, then on the remaining dates."
    ++ fractionLine billed.isSome now 4 ++ fractionLine billed.isSome later 4
  let useTest := s.usedBySelfOrLeasedToQualifiedFarmerSubstantiallyAllTen
  let t := metTest
  [fractionLine ok x.liability 4,taxLine ok "Four annual payments on unextended return dates starting with the year of sale.",
   balance (e==some .failureDay) ++ taxLine (e==some .failureDay) "Unpaid balance due that day.",
   balance (e==some .deathYearDue) ++ taxLine (e==some .deathYearDue) "Pay with the return for the year of death.",
   entity,deficiency,t s.timelyOwnerElection,taxLine x.partnershipOrSCorp "Election belongs to the partner or shareholder.",
   t ok,baseLine ok x.liability,baseLine ok s.netRegularWith,baseLine ok s.netRegularExcludingGain,
   baseLine ok x.creditsABDWith,t (s.usReal && useTest && s.enforceableFarmOnlyTenMoreYears),t useTest,
   t (useTest && !x.tenant),t (useTest && x.tenant),t useTest,t s.enforceableFarmOnlyTenMoreYears,
   t (useTest && x.ownerThroughEntity),numbers useTest 2032,t s.individualActivelyFarmingBuyer,
   taxLine ok "File a copy of the enforceable restriction with the return."]
end FarmInstallment

def divestingByOrder : Divestiture :=
  ⟨⟨.judicialSectionB6,true,.judicialConferenceOrDesignee,true,true,⟨2025,5,1⟩,90000,23000,
    [⟨⟨2025,6,29⟩,80000,true,true⟩]⟩,.trusteeForOfficer,0⟩
def partnerOnExit (years : Nat) : InterestGains :=
  ⟨⟨true,true,true,true,true,false,false,false,54000,19000,true,false,some years,17000,11000⟩,
    false,true,false,false,true,true⟩
def farmSettlement (startDate : Nat) : FarmInstallment :=
  ⟨⟨startDate,240000,true,true,true,true,true,0,0⟩,69300,1000,34500,2200,true,true,false,0,.normal⟩

theorem gain_reclassification_and_tax_payment :
    (partnerOnExit 3).converted=41000 ∧ (partnerOnExit 4).converted=35000 ∧
    exitTerms divestingByOrder.sale=(10000,[13000]) ∧
    (farmSettlement 20250101).terms=none ∧
    (farmSettlement 20260101).terms=some (.equalQuartersDueEachReturnUnextended 36000) := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
