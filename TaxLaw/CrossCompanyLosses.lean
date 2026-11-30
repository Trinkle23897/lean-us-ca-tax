import TaxLaw.BuiltInAtChange

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

inductive AcquisitionPath where
  | stock (directOrIndirect : Elections.Holding)
  | assets (transaction : TransferStructure)
  deriving Repr, ToJson, FromJson
def acquisition384 : AcquisitionPath → Option Bool
  | .stock h => if CompanyGroupLaw.sharesOK h then some (Elections.affiliatedShares h) else none
  | .assets t => do
      guard (t.test == .ordinary)
      let forms ← [Reorg.Kind.mergerA,.assetsC,.controlledD].mapM (route368 t)
      return t.assetTransfer && forms.contains true

-- For a stable parent chain each link records the *lowest* voting
-- power and value percentages throughout the stated period. Other
-- controlled-group patterns require the modified §1563 determination.
inductive RelatedBeforePurchase where
  | separate
  | parentChain (since : Date) (links : List Elections.Holding)
  | establishedOtherGroup (since : Date)
  deriving Repr, ToJson, FromJson
def moreThanHalfBoth (p : Elections.Holding) :=
  CompanyGroupLaw.sharesOK p && 2*p.votes.owned > p.votes.total && 2*p.value.owned > p.value.total
def commonOver (x : RelatedBeforePurchase) (start day : Date) : Option Bool := do
  match x with
  | .separate => return false
  | .parentChain since links =>
    guard (since.valid && since.stamp ≤ day.stamp && !links.isEmpty && links.all CompanyGroupLaw.sharesOK)
    return since.stamp ≤ start.stamp && links.all moreThanHalfBoth
  | .establishedOtherGroup since =>
    guard (since.valid && since.stamp ≤ day.stamp)
    return decide (since.stamp ≤ start.stamp)

structure AcquisitionPair where
  path : AcquisitionPath
  day : Date
  gainIssuerOrigin : Date
  lossIssuerOrigin : Date
  commonOwners : RelatedBeforePurchase
  ownLossAfterAffiliatedAggregation : Bool
  predecessorGroupAndSoleAcquisitionPathConfirmed : Bool
  deriving Repr, ToJson, FromJson
def commonStart (p : AcquisitionPair) :=
  latestDay (firstOfEndingYears p.day 5) (latestDay p.gainIssuerOrigin p.lossIssuerOrigin)
def commonThroughPurchase (p : AcquisitionPair) : Option Bool := do
  guard (p.predecessorGroupAndSoleAcquisitionPathConfirmed && p.day.valid &&
    (ISO.afterMonths p.day 60).valid && p.gainIssuerOrigin.valid && p.gainIssuerOrigin.stamp ≤ p.day.stamp &&
    p.lossIssuerOrigin.valid && p.lossIssuerOrigin.stamp ≤ p.day.stamp)
  commonOver p.commonOwners (commonStart p) p.day

structure AcquisitionYear where
  involved : AcquisitionPair
  year : EnterpriseLaw.MeasuringYear
  recognition : Recognitions
  totalIncome : Nat
  earlierCarry : Nat
  lossDuringAcquisitionYear : Nat := 0
  acquisitionLossThroughDateByRule : Option Nat := none
  lossIssuerPosition : Option Recognitions := none
  capitalLossOrExcessCredit : Bool := false
  deriving Repr, ToJson, FromJson

def earlierCurrentLoss (p : AcquisitionYear) :=
  let days := civilDay p.involved.day+1-civilDay p.year.begins
  p.acquisitionLossThroughDateByRule.getD (DRD.ratio days (calendarDays381 p.year) p.lossDuringAcquisitionYear)
def accumulatedLoss384 (p : AcquisitionYear) :=
  (p.lossIssuerPosition.map (fun a => builtInRestriction a p.involved.day p.year)).getD 0
def computed384 (x : AcquisitionYear) : Option Reorg.Acquisition := do
  let p := x.involved
  let r := x.recognition
  guard (EnterpriseLaw.annualPeriod x.year && validRecognitions r && x.lossIssuerPosition.all validRecognitions &&
    p.day.stamp ≤ x.year.ends.stamp && earlierCurrentLoss x ≤ x.lossDuringAcquisitionYear &&
    (x.year.begins.stamp ≤ p.day.stamp || (x.lossDuringAcquisitionYear == 0 && x.acquisitionLossThroughDateByRule.isNone)))
  let covered ← acquisition384 p.path
  let common ← commonThroughPurchase p
  return ⟨covered,p.ownLossAfterAffiliatedAggregation,common,
    gainSum r p.day x.year true,unrealizedGain r.position-r.prior384GainsOtherwiseOffset,x.totalIncome⟩
def capacity384 (x : AcquisitionYear) := (computed384 x).map Reorg.separateGains
def preacquisitionTotal (x : AcquisitionYear) :=
  x.earlierCarry+earlierCurrentLoss x+accumulatedLoss384 x

def boughtPair (vote : Nat) : AcquisitionPair :=
  let t := {cashC 1 200000 with otherwiseStatutoryMerger := true}
  ⟨.assets t,⟨2025,6,30⟩,⟨2021,9,1⟩,⟨2009,1,1⟩,
   .parentChain ⟨2021,9,1⟩ [⟨⟨vote,100⟩,⟨51,100⟩⟩],false,true⟩
def boughtCompany (vote : Nat) : AcquisitionYear :=
  let r : Recognitions :=
    {position := {assets := [⟨.included,1000000,700000⟩]},
     events := [unsourcedRealization],methodAndNonrecognitionAdjustmentsVerified := true}
  ⟨boughtPair vote,EnterpriseLaw.calendar25,r,365000,340000,0,none,none,false⟩
theorem strict_group_both_shorter_history :
    commonStart (boughtPair 51) = ⟨2021,9,1⟩ ∧
    capacity384 (boughtCompany 50) = some 305000 ∧
    capacity384 (boughtCompany 51) = some 365000 ∧
    commonThroughPurchase {boughtPair 51 with commonOwners := .establishedOtherGroup ⟨2021,9,2⟩} = some false ∧
    ¬moreThanHalfBoth ⟨⟨51,100⟩,⟨50,100⟩⟩ := by decide +kernel
theorem actual_evidence_or_own_loss :
    let q := boughtCompany 50
    let disproved := {q.recognition with events := [{unsourcedRealization with held := some false}]}
    capacity384 {q with recognition := disproved} = some 365000 ∧
    capacity384 {q with involved := {q.involved with ownLossAfterAffiliatedAggregation := true}} = some 365000 ∧
    ¬withinRecognition q.involved.day ⟨2030,6,30⟩ := by decide +kernel
end TaxLaw.CorporateEarningsLaw
