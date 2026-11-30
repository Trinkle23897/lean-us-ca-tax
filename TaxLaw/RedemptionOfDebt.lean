import TaxLaw.HolderElectionsAndCoupons
import TaxLaw.CorporateAllowances
namespace TaxLaw.CompanyGroupLaw
open Lean
open California (Date)

structure EarlyCall where
   issued : Date
   acquired : Date
   callDate : Date
   earliestContractualCall : Date
   taxableElectedBondCalledThisYear : Bool
   openingAdjustedLossBasis : Nat
   received : Nat
   payableAtMaturity : Nat
   deriving Repr,ToJson,FromJson

def EarlyCall.withinThreeYearsOfIssue (b : EarlyCall) :=
    decide (b.earliestContractualCall.stamp≤b.issued.stamp+30000)

/-- Assume issuance and all call dates are known. For a leap-day
    issuance the last qualifying day in the third year is Feb. 28. -/
def onCall (s : Bool) (x : EarlyCall) : Option Nat :=
    if !x.issued.valid || !x.acquired.valid || !x.callDate.valid ||
       x.issued.stamp>x.acquired.stamp || x.acquired.stamp>x.callDate.stamp || !x.earliestContractualCall.valid ||
       x.earliestContractualCall.stamp<x.issued.stamp || x.earliestContractualCall.stamp>x.callDate.stamp then none else
    some (if x.taxableElectedBondCalledThisYear && (!s ||
       (x.issued.stamp>19510122 && x.acquired.stamp>19540122 && x.withinThreeYearsOfIssue))
      then x.openingAdjustedLossBasis-max x.received x.payableAtMaturity else 0)

theorem remainder_when_called (s : Bool) (x : EarlyCall) (v : Nat) :
    onCall s x=some v ↔ x.issued.valid ∧ x.acquired.valid ∧ x.callDate.valid ∧
      x.issued.stamp≤x.acquired.stamp ∧ x.acquired.stamp≤x.callDate.stamp ∧
      x.earliestContractualCall.valid ∧ x.issued.stamp≤x.earliestContractualCall.stamp ∧
      x.earliestContractualCall.stamp≤x.callDate.stamp ∧
      v=(if x.taxableElectedBondCalledThisYear ∧
            (¬s ∨ (x.withinThreeYearsOfIssue ∧ 19510122<x.issued.stamp ∧ 19540122<x.acquired.stamp))
          then min (x.openingAdjustedLossBasis-x.payableAtMaturity) (x.openingAdjustedLossBasis-x.received)
          else 0) := by
    have best : x.openingAdjustedLossBasis-max x.received x.payableAtMaturity =
        min (x.openingAdjustedLossBasis-x.payableAtMaturity) (x.openingAdjustedLossBasis-x.received) := by omega
    simp [onCall,best];grind

structure IssuerRedemption where
   issued : Date
   repurchased : Date
   paidOrIncurredByIssuerOfDebt : Bool
   convertibleIssuerOr1563a1Group : Bool
   specifiedCallPremiumOnBindingDate : Option Date
   issuePrice1273or1274 : Nat
   deductedDiscount : Nat
   alreadyTaxedPremium : Nat
   normalCall : Nat
   repurchasePrice : Nat
   establishedBorrowingOnly : Nat
   deriving Repr,ToJson,FromJson

def modernTerms (s : Bool) (p : IssuerRedemption) :=
    p.issued.valid && p.repurchased.valid && p.issued.stamp≤p.repurchased.stamp &&
    (p.specifiedCallPremiumOnBindingDate.getD p.repurchased).valid &&
    (p.specifiedCallPremiumOnBindingDate.getD p.repurchased).stamp≤p.repurchased.stamp &&
    (!s || p.repurchased.stamp≥20150101) && p.repurchased.stamp>20120214 &&
    p.alreadyTaxedPremium≤p.issuePrice1273or1274+p.deductedDiscount

def issueAfterInterest (s : Bool) (p : IssuerRedemption) :=
    p.issuePrice1273or1274+p.deductedDiscount-
        (if s && p.issued.stamp≤19130228 then 0 else p.alreadyTaxedPremium)

def priorBinding (p : IssuerRedemption) :=
    p.specifiedCallPremiumOnBindingDate.any (·.stamp≤19690422)

def premiumBar (s : Bool) (p : IssuerRedemption) : Option Nat :=
    if !modernTerms s p then none else
    let item : DRD.Buyback := ⟨p.convertibleIssuerOr1563a1Group,priorBinding p,
       p.repurchasePrice,issueAfterInterest s p,p.normalCall,p.establishedBorrowingOnly⟩
    some (if p.paidOrIncurredByIssuerOfDebt && item.debtConvertibleIntoIssuerOrGroup &&
        !item.originalBindingObligationByApril221969 then DRD.denied item else 0)

def eligibleRedemption (x : IssuerRedemption) :=
    x.paidOrIncurredByIssuerOfDebt ∧ x.convertibleIssuerOr1563a1Group ∧
      ¬priorBinding x
    deriving Decidable

theorem conversion_excess (s : Bool) (b : IssuerRedemption) (v : Nat) :
   premiumBar s b=some v ↔ modernTerms s b ∧
     v=(if eligibleRedemption b then
      b.repurchasePrice-(b.establishedBorrowingOnly+issueAfterInterest s b+b.normalCall) else 0) := by
    simp [premiumBar,eligibleRedemption,DRD.denied];grind

def fourYearCall : EarlyCall :=
    ⟨⟨2021,3,1⟩,⟨2021,3,5⟩,⟨2025,3,1⟩,⟨2025,3,1⟩,true,111000,99000,100000⟩

def partialBorrowingCost : IssuerRedemption :=
    ⟨⟨2022,1,18⟩,⟨2025,2,1⟩,true,true,none,97500,1200,0,1200,108200,3000⟩
end TaxLaw.CompanyGroupLaw
