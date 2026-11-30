import TaxLaw.SuccessorConsequences
namespace TaxLaw.EntityIncomeLaw
open Lean
open Reorg (Owner Unwind TerminalProperty Resolution Character)

def liquidationSeries (s : Resolution) :=
  s.completeCancellation && s.seriesUnderLiquidationPlan
theorem series_cancelling_all (p : Resolution) (b : Bool) :
   some (liquidationSeries p) = some b ↔ (b ↔ p.completeCancellation ∧ p.seriesUnderLiquidationPlan) := by
   simp [liquidationSeries]; grind

def receivesExempt (p : Resolution) (x : Owner) :=
    x.corporation && DRD.held x.continuous 8000 && x.receivesForStockAndAllConditions && Reorg.period p

def receivedAs (x : Unwind) := Reorg.treatment x.plan x.holder
theorem shareholder_effect (x : Unwind) (v : Character) :
    some (receivedAs x)=some v ↔
    let s := x.holder
    let t := x.plan
    (¬Reorg.full t ∧ v = .other) ∨
    (Reorg.full t ∧
     ((s.foreignRecipientAndApplicableHoldingCompany ∧
         ((s.foreignCFC ∧ v = .stockExchange) ∨ (¬s.foreignCFC ∧ v = .see301))) ∨
      (¬s.foreignRecipientAndApplicableHoldingCompany ∧
         ((receivesExempt t s ∧ v = .nonrecognition s.dividendsPaidDeductionOfRICorREIT) ∨
          (¬receivesExempt t s ∧ ((s.personalHolding316b2B ∧ v = .see301) ∨
                                   (¬s.personalHolding316b2B ∧ v = .stockExchange))))))) := by
   simp [receivedAs,Reorg.treatment,receivesExempt]; grind

structure LiquidationItem where
    property : TerminalProperty
    entitled80PercentRecipient : Bool
    otherwise332Applies : Bool
    barred337 : Bool
    importsNetLossOnQualifyingProperty : Bool
    deriving Repr,ToJson,FromJson

def liquidatingIssuer (x : LiquidationItem) :=
  Reorg.issuerRecognition x.property (x.entitled80PercentRecipient && !x.barred337)
    (!x.entitled80PercentRecipient && x.otherwise332Applies)

def assetBasis (x : LiquidationItem) :=
   Reorg.receivedBasis x.property x.entitled80PercentRecipient
     (liquidatingIssuer x != 0) x.importsNetLossOnQualifyingProperty

theorem acquired_basis (x : LiquidationItem) (n : Nat) :
   some (assetBasis x)=some n ↔
   let carry := x.entitled80PercentRecipient ∧ ¬x.importsNetLossOnQualifyingProperty ∧ liquidatingIssuer x=0
   (carry ∧ n=x.property.basis) ∨ (¬carry ∧ n=x.property.value) := by
   simp [assetBasis,Reorg.receivedBasis]; grind

/-- Subject to §336(a). Liabilities count even where they exceed FMV. -/
theorem issuer_gain_and_loss (x : LiquidationItem) (n : Int) :
   some (liquidatingIssuer x)=some n ↔
     let a := x.property
     let sale := max a.value a.encumbrances
     let under337 := x.entitled80PercentRecipient ∧ ¬x.barred337
     let barLoss := (¬x.entitled80PercentRecipient ∧ x.otherwise332Applies) ∨ Reorg.relatedLossBar a
     let disallowed := if a.acquiredToRecognizeLossIncludingPresumption then a.initialBuiltInLoss else 0
     (under337 ∧ n=0) ∨
       (¬under337 ∧ ((a.basis≤sale ∧ n=(sale:Int)-a.basis) ∨
        (sale<a.basis ∧ ((barLoss ∧ n=0) ∨
        (¬barLoss ∧ n=-(Int.ofNat (a.basis-sale-disallowed))))))) := by
   simp [liquidatingIssuer,Reorg.issuerRecognition,Reorg.saleValue]; grind

def contributedProperty (debt : Nat) : LiquidationItem :=
   ⟨⟨9000,12000,debt,true,true,true,false,0⟩,false,false,false,false⟩

structure UsingForUBIT where
   parent : Owner
   qualifiedLiquidationToThisParent : Bool
   disposalOrCessationOfTaxableUse : Bool
   otherwiseRecognizedInitially : Nat
   gainThenRealized : Nat
   deriving Repr,ToJson,FromJson

def exemptionCatchUp (s : UsingForUBIT) :=
    let skipped := Reorg.upstream s.qualifiedLiquidationToThisParent s.parent
    (skipped, if skipped && s.parent.exemptOtherThan521 && s.disposalOrCessationOfTaxableUse
        then min s.otherwiseRecognizedInitially s.gainThenRealized else 0)

theorem discontinuing_unrelated_business (x : UsingForUBIT) (r : Bool × Nat) :
   some (exemptionCatchUp x)=some r ↔
    (r.1 ↔ x.qualifiedLiquidationToThisParent ∧ (¬x.parent.exemptOtherThan521 ∨ x.parent.usedImmediatelyFor511)) ∧
    let later := r.1 ∧ x.parent.exemptOtherThan521 ∧ x.disposalOrCessationOfTaxableUse
    (later ∧ r.2=min x.otherwiseRecognizedInitially x.gainThenRealized) ∨ (¬later ∧ r.2=0) := by
   cases r; simp [exemptionCatchUp,Reorg.upstream]; grind

def taxFreeParent (unrelated : Bool) : UsingForUBIT :=
   ⟨{(Reorg.terminate 8000).holder with exemptOtherThan521 := true,usedImmediatelyFor511 := unrelated},
     true,true,12000,15000⟩
end TaxLaw.EntityIncomeLaw
