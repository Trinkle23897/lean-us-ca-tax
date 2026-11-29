import TaxLaw.ConstructiveSale
namespace TaxLaw.Markets
open Lean SourceReading

inductive Position where
  | simultaneousSaleContract | straddle | marketedAsCapital | regulatoryEquivalent | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure TimeContract where
  position : Position
  expectedReturnSubstantiallyAllTimeValue : Bool
  ordinaryDealerOrCommoditiesTrader : Bool
  limitedInterestExceptionToExclusion : Bool
  netInvestment : Nat
  semiannual120PercentAFRNominalBP : Nat
  completedHalfYears : Nat
  reductionsAndPriorOrdinary : Nat
  investmentBasisBeforeTransaction : Nat
  whenIncludedValue : Nat
  terminationProceeds : Nat
  otherwiseLong : Bool
  deriving Repr, ToJson, FromJson
def applies1258 (x : TimeContract) :=
  x.position != .other && x.expectedReturnSubstantiallyAllTimeValue &&
    (!x.ordinaryDealerOrCommoditiesTrader || x.limitedInterestExceptionToExclusion)
def imputed (x : TimeContract) :=
  let d := 20000^x.completedHalfYears
  let n := (20000+x.semiannual120PercentAFRNominalBP)^x.completedHalfYears
  (2*x.netInvestment*(n-d)+d)/(2*d)-x.reductionsAndPriorOrdinary
def ordinaryTime (x : TimeContract) :=
  if applies1258 x then
    min (imputed x) (x.terminationProceeds-min x.investmentBasisBeforeTransaction x.whenIncludedValue)
  else 0
def converted (x : TimeContract) :=
  let n := ordinaryTime x
  let overall : Int := (x.terminationProceeds:Int)-x.investmentBasisBeforeTransaction
  {categorized x.otherwiseLong (overall-n) with ordinary := (n:Int)}
def timeInvestment : Article "US:1258" := ⟨direct applies1258 converted⟩
theorem split_time_value (x : TimeContract) :
    (converted x).net = (x.terminationProceeds:Int)-x.investmentBasisBeforeTransaction ∧
    ordinaryTime x ≤ imputed x := by
  simp only [converted,Entry.net,categorized,ordinaryTime]; grind

structure Synthetic where
  qualifyingFinancialAsset : Bool
  longSwapForwardComparableCallPutOrPrescribed : Bool
  everyPartMarked : Bool
  otherwiseLongGain : Nat
  underlyingProvenByClearEvidence : Option Nat
  takesDelivery : Bool
  priorYearsUnderpaymentInterest : Nat
  deriving Repr, ToJson, FromJson
def applies1260 (x : Synthetic) :=
  x.qualifyingFinancialAsset && x.longSwapForwardComparableCallPutOrPrescribed &&
    !x.everyPartMarked && x.otherwiseLongGain > 0
def excessReturn (x : Synthetic) := x.otherwiseLongGain - x.underlyingProvenByClearEvidence.getD 0
structure DeemedOwner where
  currentOrdinary : Nat
  currentUnderlyingRateLong : Nat
  alreadyAccountedOnDelivery : Nat
  additionalInterestOutsideAMT : Nat
  deriving DecidableEq, Repr, ToJson
def simulate (x : Synthetic) : DeemedOwner :=
  let n := excessReturn x
  ⟨n,if x.takesDelivery then 0 else x.otherwiseLongGain-n,if x.takesDelivery then n else 0,
   if n == 0 then 0 else x.priorYearsUnderpaymentInterest⟩
def constructiveOwnership : Article "US:1260" := ⟨direct applies1260 simulate⟩
theorem burden_of_proof (x : Synthetic) (noneFiled : x.underlyingProvenByClearEvidence = none) :
    (simulate x).currentOrdinary = x.otherwiseLongGain ∧ (simulate x).currentUnderlyingRateLong = 0 := by
  simp [simulate,excessReturn,noneFiled]
theorem delivered (x : Synthetic) (h : x.takesDelivery) :
    (simulate x).currentUnderlyingRateLong = 0 ∧
     (simulate x).alreadyAccountedOnDelivery = (simulate x).currentOrdinary := by simp [simulate,h]

structure Convert where
  personal : Personal.Input
  term : TimeContract
  fixedPeriodsCapitalNettingAndOtherEffectsEstablished : Bool
  deriving Repr, ToJson, FromJson
structure ConvertTax where
  accruedAvailable : Nat
  lossOnJoining : Nat
  treated : Entry
  owner : Personal.Output
  deriving Repr, ToJson
def timeSale (q : Convert) : Except String ConvertTax := do
  let x := q.term
  if !q.fixedPeriodsCapitalNettingAndOtherEffectsEstablished || !applies1258 x ||
      x.completedHalfYears > 60 || x.semiannual120PercentAFRNominalBP > 10000 then
    throw "Use capital return, fixed investment, complete semiannual periods and certified 120% applicable rate. Account separately for unlike built-in loss character, variable investments, straddles and netting."
  let e := converted x
  return ⟨imputed x,x.investmentBasisBeforeTransaction-x.whenIncludedValue,e,
          ← passive q.personal (dual e e)⟩
-- Synthetic 6% adjusted rate, not a finding for any actual loan date.
def pairedSale (loss : Nat) : Convert :=
  ⟨pay 204000,⟨.straddle,true,false,false,100000,600,3,0,100000+loss,100000,120000,true⟩,true⟩
end TaxLaw.Markets
