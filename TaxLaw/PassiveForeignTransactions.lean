import TaxLaw.QualifiedFinanceCompany
import TaxLaw.ForeignInsuranceInvestments

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Markets (Fraction)
inductive PassiveType where
  | dividend | interest | royalty | rent | annuity | yieldAsset | trustFund | idleAsset
  | partnership | commodity | currency | interestEquivalent | swap | substituteDividend | personalService | unrelated
  deriving Repr, ToJson, FromJson, DecidableEq
structure InternationalRelation where
  directReverseOrIndirect : Overseas.Equity := Overseas.percentOwned 0
  sameOwnersOfIssuer : Overseas.Equity := Overseas.percentOwned 0
  sameOwnersOfOtherEntity : Overseas.Equity := Overseas.percentOwned 0
  deriving Repr, ToJson, FromJson
def commonForeignControl (a : InternationalRelation) :=
  Overseas.controlled a.sameOwnersOfIssuer && Overseas.controlled a.sameOwnersOfOtherEntity
def foreignRelated (a : InternationalRelation) :=
  Overseas.controlled a.directReverseOrIndirect || commonForeignControl a
structure PassiveAttributes where
  kind : PassiveType
  inventory : Bool := false
  yieldExcludedActiveLeaseFinanceInsurance : Bool := false
  capitalOrProfitsMaximum : Fraction := ⟨0,1⟩
  lookThroughAssetWouldQualify : Bool := false
  identifiedOrdinaryOr1231Hedge : Bool := false
  activeAndSubstantiallyAllOrdinary : Bool := false
  directCurrencyNeed : Bool := false
  designatedByOthers : Bool := false
  namedInContract : Bool := false
  namedServiceOwnerHigh : Fraction := ⟨0,1⟩
  dispositionOfServiceContract : Bool := false
  leaseActive : Bool := false
  foreignAircraftOrShip : Bool := false
  activeLeasingExpense : Nat := 0
  leaseProfit : Nat := 0
  exportFinancingBank : Bool := false
  dealerNormalCourse : Bool := false
  securitiesDealerLocalBusinessAndAntiAbuse : Bool := false
  sameCountryCorporationWithSubstantialAssets : Bool := false
  propertyUsedInCountryRelatedCorporation : Bool := false
  paymentThroughCorporatePartner : Bool := false
  heldDuringAccumulation : Bool := false
  tieredDeemedDividend964 : Bool := false
  lowersPayerSubpart : Bool := false
  increasesQualifiedDeficit : Bool := false
  relatedCFCNonSubpartNonECI : Bool := false
  factoringInterestEquivalent : Bool := false
  swapReclassifiedToHedgedItem : Bool := false
  deriving Repr, ToJson, FromJson
def quarterOrMore (f : Fraction) := f.valid && 4*f.owned ≥ f.total
def designatedService (p : PassiveAttributes) :=
  (p.designatedByOthers || p.namedInContract) && quarterOrMore p.namedServiceOwnerHigh
def passiveGainKind (k : PassiveType) := k matches .yieldAsset | .trustFund | .idleAsset | .partnership
def passivePrimaFacie (x : PassiveAttributes) : Bool :=
  match x.kind with
  | .unrelated => false
  | .partnership => !x.inventory && (!quarterOrMore x.capitalOrProfitsMaximum || x.lookThroughAssetWouldQualify)
  | .yieldAsset => !x.inventory && !x.yieldExcludedActiveLeaseFinanceInsurance
  | .idleAsset | .trustFund => !x.inventory
  | .commodity => !x.identifiedOrdinaryOr1231Hedge && !x.activeAndSubstantiallyAllOrdinary
  | .currency => !x.directCurrencyNeed
  | .personalService => designatedService x
  | _ => true
def rentalOrRoyalty (k : PassiveType) := k == .rent || k == .royalty
def activeUnrelatedLease (p : PassiveAttributes) (related : Bool) :=
  rentalOrRoyalty p.kind && !related && (p.leaseActive ||
    (p.kind == .rent && p.foreignAircraftOrShip && 10*p.activeLeasingExpense ≥ p.leaseProfit))
def dealerIncome (p : PassiveAttributes) :=
  p.dealerNormalCourse &&
  match p.kind with
  | .rent | .annuity | .royalty => false
  | .interest | .dividend | .interestEquivalent | .substituteDividend => p.securitiesDealerLocalBusinessAndAntiAbuse
  | _ => true
def ordinaryYield (k : PassiveType) := k matches .dividend | .interest | .rent | .royalty
def relatedAtHome (p : PassiveAttributes) (related : Bool) (special : StatutoryInterest) :=
  related &&
  match p.kind with
  | .dividend => p.sameCountryCorporationWithSubstantialAssets && p.heldDuringAccumulation && !p.tieredDeemedDividend964
  | .interest => p.sameCountryCorporationWithSubstantialAssets && !p.lowersPayerSubpart &&
                 !p.increasesQualifiedDeficit && special != .portfolio881
  | .rent | .royalty => p.propertyUsedInCountryRelatedCorporation && !p.lowersPayerSubpart && !p.increasesQualifiedDeficit
  | _ => false
def relatedLookThrough (p : PassiveAttributes) (related : Bool) :=
  related && p.relatedCFCNonSubpartNonECI &&
  (ordinaryYield p.kind || (p.kind == .interestEquivalent && p.factoringInterestEquivalent)) &&
  (p.kind == .dividend || (!p.lowersPayerSubpart && !p.increasesQualifiedDeficit))
def exportInterest954 (p : PassiveAttributes) (statutory : StatutoryInterest) :=
  p.kind == .interest && p.exportFinancingBank && statutory != .receivable864
def passiveExclusion (p : PassiveAttributes) (related : Bool) (statutory : StatutoryInterest) :=
  activeUnrelatedLease p related || exportInterest954 p statutory || dealerIncome p ||
  relatedAtHome p related statutory || relatedLookThrough p related
def affiliatedInterest : PassiveAttributes :=
  {kind := .interest,sameCountryCorporationWithSubstantialAssets := true,relatedCFCNonSubpartNonECI := true}
theorem deficit_blocks_both_interest_exceptions :
    passiveExclusion affiliatedInterest true .ordinary ∧
    !passiveExclusion {affiliatedInterest with increasesQualifiedDeficit := true} true .ordinary ∧
    !passivePrimaFacie {kind := .partnership,capitalOrProfitsMaximum := ⟨25,100⟩} ∧
    passivePrimaFacie {kind := .partnership,capitalOrProfitsMaximum := ⟨24,100⟩} := by decide +kernel
end TaxLaw.CorporateEarningsLaw
