import TaxLaw.ExemptionComponents
import TaxLaw.SpecialTrusts

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open TrustIncome
deriving instance Repr, ToJson, FromJson for Settlement

structure NativeAccount where
  -- Section 641(b) taxable income before any distribution deduction.
  statement : Settlement
  compliantPriorElection : Bool := false
  trusteeFilesTimelyIncludingExtensions : Bool := true
  statementAttached : Bool := true
  adjustedNetCapitalGainIncludingEligibleDividends : Nat
  unrestrictedInterestTransferPermitted : Bool := false
  sponsoringStockDispositionPermitted : Bool := false
  sponsorAssetsTransferredAfter : Bool := false
  dispositionSolelyForRedemptionOrLiquidation : Bool := false
  fmvAssetsAtDisqualification : Nat := 0
  shareholderDispositionLoss : Nat := 0
  aggregateAdjustmentOnDisposedShares : Nat := 0
  deriving Repr, ToJson, FromJson

namespace NativeAccount
def invalid (x : NativeAccount) :=
  !x.dispositionSolelyForRedemptionOrLiquidation && (x.unrestrictedInterestTransferPermitted ||
   (x.sponsoringStockDispositionPermitted && x.sponsorAssetsTransferredAfter))
def elected (x : NativeAccount) :=
  x.statement.electedNativeAndQualified && !x.invalid &&
    (x.compliantPriorElection || (x.trusteeFilesTimelyIncludingExtensions && x.statementAttached))
def tax (x : NativeAccount) :=
  if !x.elected then none else
    some ((x.statement.taxable-
           x.adjustedNetCapitalGainIncludingEligibleDividends+5)/10)
def classifyDraw (x : NativeAccount) :=
  let p := x.statement
  let current := x.statement.taxable-p.incomeTaxPaid+p.exempt103
  classify p.amount current p.priorEligible p.sponsorEP
def inclusion (x : NativeAccount) :=
  if x.invalid && x.compliantPriorElection then min x.fmvAssetsAtDisqualification x.statement.sponsorEP else 0

def lines (x : NativeAccount) : List EstimateLine :=
  let d := x.classifyDraw
  let enabled := x.elected
  let t := metTest
  let val := baseLine enabled
  let breakage := x.invalid && x.compliantPriorElection
  let stock := x.sponsoringStockDispositionPermitted && !x.dispositionSolelyForRedemptionOrLiquidation
  [t enabled,t enabled,knownDollars x.tax,rateAtRow enabled 0 100,t enabled,
   t enabled,t (x.statement.electedNativeAndQualified && !x.invalid),t x.trusteeFilesTimelyIncludingExtensions,
   t x.statementAttached,t enabled,t enabled,taxLine enabled "Election is irrevocable.",
   val 0,taxLine enabled "Do not reduce sponsor earnings and profits on contribution.",
   val x.statement.amount,val d.top,val d.next,val d.third,val d.remaining,
   taxLine (enabled && d.third>0) "Use §643(e) and omit §311(b) recognition.",
   t x.invalid,t x.invalid,t breakage,taxLine breakage "Election ceases from the first day of the affected year.",
   t breakage,baseLine breakage x.inclusion,baseLine breakage (x.statement.sponsorEP-x.inclusion),
   t (stock && x.sponsorAssetsTransferredAfter),t stock,t x.sponsorAssetsTransferredAfter,
   t (stock && x.sponsorAssetsTransferredAfter),t x.dispositionSolelyForRedemptionOrLiquidation,
   val x.statement.taxable,t enabled,t enabled,
   t x.statement.electedNativeAndQualified,t x.statement.electedNativeAndQualified,
   t x.statement.electedNativeAndQualified,t x.statement.electedNativeAndQualified,
   baseLine (enabled || x.compliantPriorElection) (x.shareholderDispositionLoss-x.aggregateAdjustmentOnDisposedShares),
   taxLine enabled "File the information required by §6039H."]
end NativeAccount

def tribalTrust (canSell : Bool) : NativeAccount :=
  {statement:=⟨true,40000,2800,800,3000,10000,60000⟩,compliantPriorElection:=true,
   adjustedNetCapitalGainIncludingEligibleDividends:=12000,
   unrestrictedInterestTransferPermitted:=canSell,fmvAssetsAtDisqualification:=8700}

theorem native_distribution_or_earnings_shift :
    (tribalTrust false).tax=some 2800 ∧ (tribalTrust false).classifyDraw=⟨38000,3000,10000,9000⟩ ∧
    (tribalTrust true).tax=none ∧ (tribalTrust true).inclusion=8700 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
