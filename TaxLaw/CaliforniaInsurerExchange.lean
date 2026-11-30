import TaxLaw.CaptiveInsurerIncome
import TaxLaw.ForeignCorporateExchange
import TaxLaw.InsurerTransfer

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

inductive ProtectedInsurerForm where
  | ordinary | triangular368a2DorE | reportingConsolidation (ownedBP : Nat) | publicParentStock
  deriving Repr, FromJson, ToJson, DecidableEq
def protected368 : ProtectedInsurerForm → Bool
  | .ordinary => false
  | .reportingConsolidation n => 8000 ≤ n && n ≤ 10000
  | _ => true
-- §367(a)(3)(B) as it read on January 1, 2015. Include any
-- applicable regulatory exception separately under §24465(d).
inductive InsurerAssetKind where
  | inventoryOrCopyright1221 | installmentOrReceivable | foreignCurrencyOrDenominated
  | intangible936h | leasedExceptToTransferee | insuranceSubsidiaryStock | other
  deriving Repr, FromJson, ToJson, DecidableEq
def frozen367Restriction (a : InsurerAssetKind) :=
  a != .insuranceSubsidiaryStock && a != .other
structure LossOfDeferral where
  leftQualifiedOwnership : Option Date := none
  ceasedActiveUse : Option Date := none
  holderLeftGroup : Option Date := none
  marketAtFirstEvent : Nat := 0
  basisBeforeExpenseAdjustment : Nat := 0
  stockBasisAdjustment24425 : Int := 0
  firstUnreportedYear : Option Nat := none
  accelerationRequiredByFTB : Bool := false
  transfereeRetainsPropertyAndReasonableCauseWithoutWillfulNeglect : Bool := false
  completedReporting : Option Date := none
  deriving Repr, FromJson, ToJson
def endsDeferral (e : LossOfDeferral) :=
  [e.leftQualifiedOwnership,e.ceasedActiveUse,e.holderLeftGroup].filterMap id
def earliestDisposition (e : LossOfDeferral) : Option Date :=
  (endsDeferral e).foldl (fun first d => match first with
    | none => some d
    | some t => some (if d.stamp < t.stamp then d else t)) none
def acceleratedYear (e : LossOfDeferral) :=
  e.firstUnreportedYear.filter (fun y => e.accelerationRequiredByFTB &&
    !e.transfereeRetainsPropertyAndReasonableCauseWithoutWillfulNeglect &&
    (earliestDisposition e).all (fun d => y < d.year))
def assessmentFromCure (e : LossOfDeferral) : Option Date := do
  let y ← e.firstUnreportedYear
  let d ← e.completedReporting
  let last := ISO.afterMonths d 48
  guard (d.valid && d.year ≥ y && last.valid)
  return last
def basisOnExit (e : LossOfDeferral) : Int := e.basisBeforeExpenseAdjustment+e.stockBasisAdjustment24425

structure InsurerTransaction where
  transferred : Date
  finalApprovalBeforeJune232004 : Bool := false
  event : Transaction367
  protectedType : ProtectedInsurerForm := .ordinary
  toInsurer : Bool
  fromInsurer : Bool := false
  fromPart11TaxpayerOrCombinedMember : Bool
  indirectAppreciatedMove : Bool := false
  market : Nat
  adjustedBasis : Nat
  applicablePartnershipShareBP : Option Nat := none
  capitalPostVote318BP : Nat := 0
  inGroupOnTransfer : Bool
  enteredGroupByThisTransaction : Bool := false
  activeAfter : Bool
  assetKind : InsurerAssetKind
  regulationOverridesFrozenExclusion : Bool := false
  regulationDisallowsDeferral : Bool := false
  changes : LossOfDeferral := {}
  businessIncome : Bool := true
  recognizedYearApportionmentBP : Nat := 10000
  modifiedSalesBy25137 : Bool := false
  gainOnDistributionUnderRegulations : Option Nat := none
  exception332 : Bool := false
  distributorEarnings : Nat := 0
  liquidationOverlap24455 : Nat := 0
  liquidatingParentDeduction : Option BondLaw.InsurerPayment := none
  regulatoryDuplicateAmount : Nat := 0
  ftbReliefAfterAdequateShowing : Bool := false
  tribunalReliefGranted : Bool := false
  specificFindingGainRemainedTaxable : Bool := false
  datesGroupsRegulationsAndAllocationsConfirmed : Bool
  deriving Repr, FromJson, ToJson
def inForce24465 (x : InsurerTransaction) :=
  x.transferred.stamp ≥ 20040623 && !x.finalApprovalBeforeJune232004
def insurerSplit (x : InsurerTransaction) :=
  spinDistribution x.event && !x.fromInsurer && x.toInsurer
def appreciatedTransfer (x : InsurerTransaction) :=
  (x.fromPart11TaxpayerOrCombinedMember && x.market > x.adjustedBasis) || x.indirectAppreciatedMove
def contributionToInsurer (x : InsurerTransaction) :=
  x.event == .contribution && x.toInsurer && x.capitalPostVote318BP ≥ 8000
def grantedInsurerRelief (x : InsurerTransaction) :=
  (listed367a x.event || spinDistribution x.event) &&
    (x.ftbReliefAfterAdequateShowing || (x.tribunalReliefGranted && x.specificFindingGainRemainedTaxable))
def ordinaryInsurerExchange (x : InsurerTransaction) :=
  x.toInsurer && x.fromPart11TaxpayerOrCombinedMember &&
    ((listed367a x.event && !spinDistribution x.event) || contributionToInsurer x)
def initialInsurerGain (x : InsurerTransaction) :=
  DRD.ratio (x.applicablePartnershipShareBP.getD 10000) 10000 (x.market-x.adjustedBasis)
def insurerInGroup (x : InsurerTransaction) := x.inGroupOnTransfer || x.enteredGroupByThisTransaction
def activelyTransferred (x : InsurerTransaction) :=
  insurerInGroup x && (x.activeAfter || x.assetKind == .insuranceSubsidiaryStock)
def frozenExclusion (x : InsurerTransaction) :=
  frozen367Restriction x.assetKind && !x.regulationOverridesFrozenExclusion
def insurerTransferTerms (x : InsurerTransaction) : Reorg.CoveredInsurer :=
  let e := x.changes
  ⟨inForce24465 x && ordinaryInsurerExchange x,
   x.event != .contribution && protected368 x.protectedType,appreciatedTransfer x,grantedInsurerRelief x,
   activelyTransferred x && !x.regulationDisallowsDeferral,frozenExclusion x,
   (earliestDisposition e).isSome,(acceleratedYear e).isSome,
   e.transfereeRetainsPropertyAndReasonableCauseWithoutWillfulNeglect,
   initialInsurerGain x,e.marketAtFirstEvent-(basisOnExit e).toNat⟩
def event24465 (x : InsurerTransaction) := Reorg.insurerGain (insurerTransferTerms x)
def unadjustedRecognition (x : InsurerTransaction) : Option (Nat × Nat) :=
  if insurerSplit x && inForce24465 x && !grantedInsurerRelief x then
    x.gainOnDistributionUnderRegulations.map (fun n => (x.transferred.year,n))
  else match event24465 x with
  | .excepted | .openDeferral _ => none
  | .immediate amount => some (x.transferred.year,amount)
  | .dispositionYear amount => (earliestDisposition x.changes).map (fun d => (d.year,amount))
  | .includeAtReportingFailure amount => (acceleratedYear x.changes).map (fun y => (y,amount))
def insurerRecognition (x : InsurerTransaction) :=
  (unadjustedRecognition x).map (fun (y,n) => (y,n-x.regulatoryDuplicateAmount))
def liquidationH (x : InsurerTransaction) :=
  inForce24465 x && x.event == .liquidation332 && !x.exception332 && !grantedInsurerRelief x
def dividendFromLiquidation (x : InsurerTransaction) :=
  if liquidationH x && x.fromInsurer then min x.market x.distributorEarnings else 0
def qualifiedTransfer24465 (x : InsurerTransaction) :=
  let e := x.changes
  x.datesGroupsRegulationsAndAllocationsConfirmed && x.transferred.valid &&
    x.capitalPostVote318BP ≤ 10000 && x.recognizedYearApportionmentBP ≤ 10000 &&
    (match x.protectedType with | .reportingConsolidation n => n ≤ 10000 | _ => true) &&
    x.applicablePartnershipShareBP.all (fun n => n ≤ 10000 && listed367a x.event) &&
    (endsDeferral e).all (fun d => d.valid && x.transferred.stamp ≤ d.stamp) &&
    e.firstUnreportedYear.all (· ≥ x.transferred.year) && basisOnExit e ≥ 0 &&
    (!e.accelerationRequiredByFTB || e.firstUnreportedYear.isSome) &&
    (!e.completedReporting.isSome || (assessmentFromCure e).isSome) &&
    (!x.tribunalReliefGranted || x.specificFindingGainRemainedTaxable) &&
    x.liquidationOverlap24455 ≤ dividendFromLiquidation x &&
    (!(insurerSplit x && inForce24465 x && !grantedInsurerRelief x) || x.gainOnDistributionUnderRegulations.isSome) &&
    x.regulatoryDuplicateAmount ≤ ((unadjustedRecognition x).map Prod.snd).getD 0

def insurerSale : InsurerTransaction :=
  {transferred := ⟨2024,4,1⟩,event := .formation351,toInsurer := true,fromPart11TaxpayerOrCombinedMember := true,
   market := 100000,adjustedBasis := 30000,inGroupOnTransfer := false,enteredGroupByThisTransaction := true,
   activeAfter := true,assetKind := .other,
   changes := {ceasedActiveUse := some ⟨2025,9,16⟩,marketAtFirstEvent := 69000,basisBeforeExpenseAdjustment := 30000},
   datesGroupsRegulationsAndAllocationsConfirmed := true}
def insurerOmission : InsurerTransaction :=
  {insurerSale with changes := {insurerSale.changes with
     firstUnreportedYear := some 2024,accelerationRequiredByFTB := true,completedReporting := some ⟨2025,7,18⟩}}
theorem first_end_of_insurer_deferral :
    qualifiedTransfer24465 insurerSale ∧ insurerRecognition insurerSale = some (2025,39000) ∧
    insurerRecognition insurerOmission = some (2024,70000) ∧
    assessmentFromCure insurerOmission.changes = some ⟨2029,7,18⟩ ∧
    insurerRecognition {insurerOmission with changes := {insurerOmission.changes with
      transfereeRetainsPropertyAndReasonableCauseWithoutWillfulNeglect := true}} = some (2025,39000) :=
  by decide +kernel
theorem frozen_property_and_sale_cap :
    insurerRecognition {insurerSale with assetKind := .inventoryOrCopyright1221} = some (2024,70000) ∧
    insurerRecognition {insurerSale with changes := {insurerSale.changes with marketAtFirstEvent := 125000}}
      = some (2025,70000) ∧
    insurerRecognition {insurerSale with finalApprovalBeforeJune232004 := true} = none :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
