import TaxLaw.EarningsOfRealtyTrusts
import TaxLaw.MortgageHolder
namespace TaxLaw.EntityIncomeLaw
open Lean
structure PoolStatus where
   generalTests : Funds.Conduit
   onlyAssetShortfallDuringQualifiedLiquidation : Bool
   windUp : Funds.Windup
   deriving Repr,ToJson,FromJson

def adjustedConduit (s : PoolStatus) :=
    { s.generalTests with substantiallyEligibleAssetsFromDeadlineContinuously :=
       s.generalTests.substantiallyEligibleAssetsFromDeadlineContinuously ||
         (s.onlyAssetShortfallDuringQualifiedLiquidation && Funds.inLiquidation s.windUp) }

def conduitHolderTaxation (s : PoolStatus) := Funds.recognized (adjustedConduit s)

theorem qualifying_conduit (x : PoolStatus) (b : Bool) :
   some (conduitHolderTaxation x)=some b ↔
     let q := x.generalTests
     (b ↔ q.electionEveryYear ∧ q.solelyRegularAndResidual ∧ q.residualClasses=1 ∧ q.proRata ∧
        q.calendarYear ∧ q.responsibleArrangementsAndInformation ∧
        (q.substantiallyEligibleAssetsFromDeadlineContinuously ∨
          (x.onlyAssetShortfallDuringQualifiedLiquidation ∧ Funds.inLiquidation x.windUp)) ∧
        (¬q.ceasedDuringThisOrPriorYear ∨
          (q.secretaryDeterminedInadvertentAndContinued ∧ q.timelyCorrected ∧ q.allAffectedAgree))) := by
    cases b <;> simp [conduitHolderTaxation,Funds.recognized,adjustedConduit] <;> grind

def endsAfter (n : Nat) : PoolStatus :=
   ⟨{ (Funds.ninetyDays n).tests with substantiallyEligibleAssetsFromDeadlineContinuously:=false },
       true,(Funds.ninetyDays n).windup⟩

inductive Securitization where
   | remic (s : PoolStatus) | legacyFASIT (alreadyQualifiedUnderTransition : Bool) | neither
   deriving Repr,ToJson,FromJson

def assetVehicle (fasit : Bool) : Securitization → Bool
   | .remic s => !fasit && conduitHolderTaxation s
   | .legacyFASIT ok => fasit && ok
   | .neither => false

structure FranchiseMinimum where
   entity : Securitization
   otherwisePayable23153 : Nat
   deriving Repr,ToJson,FromJson
inductive FranchiseEffect where
   | outside | remit23153 (amount : Nat) (explicitPart10_2DeficiencyRule : Bool)
   deriving Repr,DecidableEq,ToJson

def securitizationCharge (fasit : Bool) (s : FranchiseMinimum) : FranchiseEffect :=
   if assetVehicle fasit s.entity then .remit23153 s.otherwisePayable23153 fasit else .outside

theorem entity_minimum (fasit : Bool) (s : FranchiseMinimum) (r : FranchiseEffect) :
    some (securitizationCharge fasit s)=some r ↔
      (¬assetVehicle fasit s.entity ∧ r = .outside) ∨
      (assetVehicle fasit s.entity ∧ r = .remit23153 s.otherwisePayable23153 fasit) := by
   simp [securitizationCharge]; grind

theorem post_start_cash_exception (s : Funds.Funding) (n : Nat) :
    some (Funds.postStartup s)=some n ↔
        let free := s.cash ∧ (s.qualifiedCleanUpOrLiquidation ∨ s.guarantee ∨
                  s.withinThreeMonths ∨ s.residualHolderQualifiedReserveOrOtherAllowed)
        ((¬s.afterStartup ∨ free) ∧ n=0) ∨ (s.afterStartup ∧ ¬free ∧ n=s.value) := by
     simp [Funds.postStartup]; grind

def prohibitedConduit (s : Funds.ConduitReturn) :=
    if s.allSpecialAmountsAndStatusConfirmed && Funds.recognized s.tests then
       some (Funds.conduitTax s).federalProhibited else none

theorem individual_losses_excluded (r : Funds.ConduitReturn) (n : Nat) :
   prohibitedConduit r=some n ↔
      r.allSpecialAmountsAndStatusConfirmed ∧ Funds.recognized r.tests ∧
       n=(r.proceeds.map fun x => if Funds.chargeable (Funds.inLiquidation r.windup) x.nature
                                      then x.gross-x.connectedCosts else 0).sum := by
    by_cases t : Funds.recognized r.tests <;>
       simp [prohibitedConduit,Funds.conduitTax,t,Funds.subjectTo100] <;> grind
end TaxLaw.EntityIncomeLaw
