import TaxLaw.LiquidatingDistributionEffects
namespace TaxLaw.EntityIncomeLaw
open Lean
deriving instance Repr,ToJson,FromJson for Reorg.CoveredInsurer
deriving instance Repr,ToJson for Reorg.InsurerEffect

def captiveRatio (x : Nat × Reorg.Captive) :=
   if Reorg.captive x.2 then 40 else if x.1 ≥ 2008 then 15 else 10

theorem insurance_ratio (x : Nat × Reorg.Captive) (n : Nat) :
   some (captiveRatio x)=some n ↔
     let related := 2*x.2.affiliatePremiaBeforeWeights > x.2.premiaBeforeWeights ∨
                 x.2.maximalPremiumRiskMeasureBP > 5000
     (related ∧ n=40) ∨ (¬related ∧ ((x.1<2008 ∧ n=10) ∨ (x.1≥2008 ∧ n=15))) := by
   simp [captiveRatio,Reorg.captive]; grind

def maximumThisYear (x : Reorg.Captive) :=
   if Reorg.permittedAmounts x then some (Reorg.insurance x) else none

theorem insurance_deemed_dividend (x : Reorg.Captive) (v : Reorg.CaptiveResult) :
   maximumThisYear x=some v ↔
   Reorg.permittedAmounts x ∧ v.predominantlyCaptive=Reorg.captive x ∧
   v.maximumThisYear=Reorg.maximumInclusion x ∧ v.deemedDividendBefore24410=x.amountFTBIncludes ∧
   v.unusedPriorInclusion+v.nextDistributionExcluded=x.previouslyIncludedNotYetDistributed+x.amountFTBIncludes ∧
   v.nextDistributionExcluded+v.nextDistributionLeft=x.laterPaidOut ∧
   (v.nextDistributionLeft=0 ∨ v.unusedPriorInclusion=0) := by
   cases v; simp [maximumThisYear,Reorg.insurance]; grind

theorem initial_ceiling (x : Reorg.Captive) :
    let permitted := x.qualifyingInsurerInControlledGroup ∧ x.majorPurposeAvoidance ∧
          100*x.annualAveragePremium ≤ captiveRatio (2025,x)*x.annualAverageIncome
    let income := DRD.ratio x.grossInvestmentOutsideGroup x.grossExGroup x.currentNet
    (¬permitted → Reorg.maximumInclusion x=0) ∧
    (permitted → Reorg.maximumInclusion x=min x.distributableShareCurrentEP (income-x.netPremiumWrittenThisYear)) := by
   simp [Reorg.maximumInclusion,captiveRatio]; grind

inductive Transferred where
    | exchange332_351_354_356_361 (triangularOrReporting80OrPublicParentStock : Bool)
    | split355or356 (distributorIsInsurer : Bool)
    | capitalContribution (postTransferAttributedVoteBP : Nat)
    | other
    deriving Repr,ToJson,FromJson

structure InsurerEvent where
    transferToInsurer : Bool
    date : California.Date
    insuranceCommissionerFinalApprovalBefore20040623 : Bool
    transaction : Transferred
    transfersAppreciatedPropertyFromTaxpayerOrCombinedGroup : Bool
    grantedRelief : Bool
    activeBusinessOrEquityOfInsuranceSubsidiary : Bool
    excludedUnder367a3BJan2015 : Bool
    leftOwnershipUseOrHoldingGroup : Bool
    ftbRequiresInclusionInEarlierFailureYear : Bool
    stillOwnedWithReasonableCauseNoWillfulNeglect : Bool
    builtIn : Nat
    laterGain : Nat
    regulatoryAndTimingQuestionsSettled : Bool
    deriving Repr,ToJson,FromJson

def insurerSubject (x : InsurerEvent) :=
    x.transferToInsurer && x.date.stamp ≥ 20040623 && !x.insuranceCommissionerFinalApprovalBefore20040623 &&
     (match x.transaction with
       | .exchange332_351_354_356_361 special => !special || x.transfersAppreciatedPropertyFromTaxpayerOrCombinedGroup
       | .split355or356 insurer => !insurer
       | .capitalContribution vote => vote ≥ 8000
       | .other => false)

def insurerReady (x : InsurerEvent) :=
    x.date.valid && x.regulatoryAndTimingQuestionsSettled &&
      (match x.transaction with | .capitalContribution vote => vote ≤ 10000 | _ => true)

def insurerTerms (x : InsurerEvent) : Reorg.CoveredInsurer :=
   ⟨insurerSubject x,false,x.transfersAppreciatedPropertyFromTaxpayerOrCombinedGroup,
    x.grantedRelief,x.activeBusinessOrEquityOfInsuranceSubsidiary,x.excludedUnder367a3BJan2015,
    x.leftOwnershipUseOrHoldingGroup,x.ftbRequiresInclusionInEarlierFailureYear,
    x.stillOwnedWithReasonableCauseNoWillfulNeglect,x.builtIn,x.laterGain⟩

def insurerEvent (x : InsurerEvent) :=
   if insurerReady x then some (Reorg.insurerGain (insurerTerms x)) else none

theorem active_property_and_disposition (x : InsurerEvent) (e : Reorg.InsurerEffect) :
   insurerEvent x=some e ↔
     insurerReady x ∧
     let taxable := insurerSubject x ∧ ¬x.grantedRelief
     let eligible := x.activeBusinessOrEquityOfInsuranceSubsidiary ∧ ¬x.excludedUnder367a3BJan2015
     let failed := x.ftbRequiresInclusionInEarlierFailureYear ∧ ¬x.stillOwnedWithReasonableCauseNoWillfulNeglect
     (¬taxable ∧ e = .excepted) ∨
     (taxable ∧ ((¬eligible ∧ e = .immediate x.builtIn) ∨
      (eligible ∧ ((failed ∧ e = .includeAtReportingFailure x.builtIn) ∨
       (¬failed ∧ ((x.leftOwnershipUseOrHoldingGroup ∧ e = .dispositionYear (min x.laterGain x.builtIn)) ∨
                   (¬x.leftOwnershipUseOrHoldingGroup ∧ e = .openDeferral x.builtIn))))))) := by
   simp [insurerEvent,insurerTerms,Reorg.insurerGain]; grind

def capitalToInsurer (vote : Nat) (leaves : Bool) : InsurerEvent :=
    ⟨true,⟨2025,7,21⟩,false,.capitalContribution vote,true,false,true,false,
       leaves,false,false,47000,32000,true⟩

structure InsurerLiquidation where
   subjectTo332and24465h2 : Bool
   parentInsurer : Bool
   distributingInsurer : Bool
   distributed : Nat
   earnings : Nat
   reliefOrRegulatoryException : Bool
   deriving Repr,ToJson,FromJson

/-- Whether §337(a) and §337(b)(1) are turned off. The second
    amount is dividend income before the §24410 deduction. -/
def insurersLiquidating (x : InsurerLiquidation) :=
   let applies := x.subjectTo332and24465h2 && !x.reliefOrRegulatoryException
   (applies && x.parentInsurer,if applies && x.distributingInsurer then min x.distributed x.earnings else 0)

theorem insurer_recipient_and_distributor (x : InsurerLiquidation) (r : Bool × Nat) :
    some (insurersLiquidating x)=some r ↔
    let applies := x.subjectTo332and24465h2 ∧ ¬x.reliefOrRegulatoryException
    (r.1 ↔ applies ∧ x.parentInsurer) ∧
     ((applies ∧ x.distributingInsurer ∧ r.2=min x.distributed x.earnings) ∨
      ((¬applies ∨ ¬x.distributingInsurer) ∧ r.2=0)) := by
   cases r; simp [insurersLiquidating]; grind
end TaxLaw.EntityIncomeLaw
