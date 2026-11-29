import TaxLaw.TargetPurchase

namespace TaxLaw.Reorg
open SourceReading Lean

structure Resolution where
  completeCancellation : Bool
  oneDistribution : Bool
  seriesUnderLiquidationPlan : Bool
  reorganizationInstead : Bool
  allWithinOneTaxableYear : Bool
  /-- §332(b)(3) requires a plan for, and actual completion
      within, three years from close of the first taxable year. -/
  seriesPlannedInThreeYears : Bool
  firstTaxYearClose : California.Date
  transferredAll : California.Date
  deriving Repr, ToJson, FromJson

def full (p : Resolution) :=
  p.completeCancellation && (p.oneDistribution || p.seriesUnderLiquidationPlan) && !p.reorganizationInstead

def period (x : Resolution) :=
  x.allWithinOneTaxableYear || (x.seriesPlannedInThreeYears &&
    x.transferredAll.stamp ≤ (ISO.afterMonths x.firstTaxYearClose 36).stamp)

def complete : Article "US:346" := ⟨direct (fun _ => true) full⟩

structure Owner where
  corporation : Bool
  /-- Minimum direct percentages after excluding §1504(a)(4)
      preferred shares, from plan adoption through receipt. -/
  continuous : DRD.Stake
  receivesForStockAndAllConditions : Bool
  foreignRecipientAndApplicableHoldingCompany : Bool
  foreignCFC : Bool
  dividendsPaidDeductionOfRICorREIT : Nat
  personalHolding316b2B : Bool
  exemptOtherThan521 : Bool
  usedImmediatelyFor511 : Bool
  deriving Repr, ToJson, FromJson

inductive Character where
  | other | stockExchange | nonrecognition (dividend : Nat) | see301
  deriving Repr, ToJson, DecidableEq

def treatment (x : Resolution) (v : Owner) : Character :=
  if !full x then .other
  else if v.foreignRecipientAndApplicableHoldingCompany then
    if v.foreignCFC then .stockExchange else .see301
  else if v.corporation && DRD.held v.continuous 8000 && v.receivesForStockAndAllConditions && period x
    then .nonrecognition v.dividendsPaidDeductionOfRICorREIT
  else if v.personalHolding316b2B then .see301 else .stockExchange

def exchangePayment : Article "US:331" := ⟨direct
  (fun t : Resolution × Owner × Nat × Nat => treatment t.1 t.2.1 == .stockExchange)
    (fun t => (t.2.2.1:Int)-t.2.2.2)⟩
def collapse : Article "US:332" := ⟨direct (fun x : Resolution × Owner => full x.1)
  (fun x => treatment x.1 x.2)⟩

def upstream (toParent : Bool) (v : Owner) :=
  toParent && (!v.exemptOtherThan521 || v.usedImmediatelyFor511)

def sheltered : Article "US:337" :=
  ⟨direct (fun x : Bool × Owner × Nat × Nat => upstream x.1 x.2.1)
    (fun t => (0,if t.2.1.exemptOtherThan521 then min t.2.2.1 t.2.2.2 else (0:Nat)))⟩

structure TerminalProperty where
  value : Nat
  basis : Nat
  encumbrances : Nat
  related : Bool
  proRata : Bool
  contributedWithinFiveYearsOrLinkedBasis : Bool
  acquiredToRecognizeLossIncludingPresumption : Bool
  initialBuiltInLoss : Nat
  deriving Repr, ToJson, FromJson

def saleValue (x : TerminalProperty) := max x.value x.encumbrances
def relatedLossBar (x : TerminalProperty) :=
  x.related && (!x.proRata || x.contributedWithinFiveYearsOrLinkedBasis)

def issuerRecognition (x : TerminalProperty) (noRecognition other332Distributee : Bool) : Int :=
  let deemed := saleValue x
  let costForLoss := x.basis - if x.acquiredToRecognizeLossIncludingPresumption then x.initialBuiltInLoss else 0
  if noRecognition then 0
  else if deemed ≥ x.basis then deemed-x.basis
  else if other332Distributee || relatedLossBar x then 0
  else -(↑(costForLoss-deemed):Int)

def endOfCompany : Article "US:336" := ⟨direct (fun _ => true)
  (fun i : TerminalProperty × Bool × Bool => issuerRecognition i.1 i.2.1 i.2.2)⟩

def receivedBasis (x : TerminalProperty) (also332 recognizedAtIssuer importedNetLoss : Bool) :=
  if also332 && !recognizedAtIssuer && !importedNetLoss then x.basis else x.value

def recipient : Article "US:334" := ⟨direct (fun _ => true)
  (fun i : TerminalProperty × Bool × Bool × Bool => receivedBasis i.1 i.2.1 i.2.2.1 i.2.2.2)⟩

def effective : Article "CA:24461" :=
  ⟨direct (fun _ => true) (fun isSection633eOtherTransitionRule : Bool => !isSection633eOtherTransitionRule)⟩

theorem no_restricted_loss (x : TerminalProperty) (t : Bool) (v : relatedLossBar x) :
    issuerRecognition x t false ≥ 0 := by
  unfold issuerRecognition; simp only [v,Bool.false_or,↓reduceIte]; split <;> simp_all <;> omega

structure Unwind where
  plan : Resolution
  holder : Owner
  item : TerminalProperty
  cash : Nat
  ownerStockBasis : Nat
  other80PercentDistributee : Bool
  importsNetLoss : Bool
  /-- Isolate a property distribution for stock. Applicable
      §336(e), other foreign and special-asset rules excluded. -/
  domesticOwnerCompleteAndAmountsReconciled : Bool
  deriving Repr, ToJson, FromJson

structure ClosingEntries where
  character : Character
  ownerExchangeAmount : Int
  ownerAssetBasis : Nat
  issuerNonrecognition337 : Bool
  issuerGainLoss : Int
  deriving Repr, ToJson, DecidableEq

def windUp (x : Unwind) : Except String ClosingEntries := do
  let v := x.holder
  let p := x.plan
  let a := x.item
  if !x.domesticOwnerCompleteAndAmountsReconciled || !DRD.validStake v.continuous ||
      !p.firstTaxYearClose.valid || !(ISO.afterMonths p.firstTaxYearClose 36).valid ||
      !p.transferredAll.valid2025 ||
      (p.allWithinOneTaxableYear && p.firstTaxYearClose.stamp < p.transferredAll.stamp) ||
      a.encumbrances > a.value || v.foreignRecipientAndApplicableHoldingCompany then
    throw "Review liquidation dates, foreign transactions, debts and special rules"
  let t := treatment p v
  let toParent ← match t with
    | .nonrecognition _ => pure true
    | .stockExchange => pure false
    | _ => throw "Review distribution, reorganization or overriding rule"
  if x.other80PercentDistributee && toParent then throw "Inconsistent parent interests"
  let blocked := upstream toParent v
  let g := issuerRecognition a blocked x.other80PercentDistributee
  let pay := x.cash + a.value - a.encumbrances
  return ⟨t,if toParent then 0 else (pay:Int)-x.ownerStockBasis,
    receivedBasis a toParent (g != 0) x.importsNetLoss,blocked,g⟩

def terminate (value : Nat) (assetCost := 100000) : Unwind :=
  ⟨⟨true,true,false,false,true,false,⟨2025,12,31⟩,⟨2025,11,15⟩⟩,
   ⟨true,⟨8000,value⟩,true,false,false,0,false,false,false⟩,
   ⟨145000,assetCost,0,true,true,false,false,0⟩,5000,85000,false,false,true⟩

theorem parent_sides :
    (windUp (terminate 8000)).toOption = some ⟨.nonrecognition 0,0,100000,true,0⟩ ∧
    (windUp (terminate 7999)).toOption = some ⟨.stockExchange,65000,145000,false,45000⟩ := by decide +kernel

end TaxLaw.Reorg
