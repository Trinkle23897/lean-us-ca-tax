import TaxLaw.WrittenProtest
import TaxLaw.BeforeLevy
namespace TaxLaw.DueProcess
open SourceReading Procedure Merchants Lean
abbrev days := California.Statute.plusDays
inductive Usage where
  | principal | ownSecondResidence | residentialOther | rentedToOther
  | businessOnly | otherAsset
  deriving Repr,DecidableEq,ToJson,FromJson
structure Seizure where
  amountOfLevy : Nat
  liabilityForLevy : Nat
  liabilityVerified : Bool
  costsOfSale : Nat
  fairMarketValue : Nat
  equityEnoughAfterExpenses : Bool
  alternativesInvestigated : Bool
  costAnalysisCompleted : Bool
  writtenJudicialAuthorizationAtRelevantStage : Bool
  businessApprovalBySpecifiedOfficerAndOtherAssetsInadequate : Bool
  procedure : TraderRights.ProcessNotice
  deriving Repr,ToJson,FromJson
structure Screening where
  smallHomeProtected : Bool
  processRulePassed : Bool
  investigationSatisfied : Bool
  costsExceedComparisonAmount : Bool
  officerOrJeopardyTestPassed : Bool
  courtNeededForLevy : Bool
  courtNeededForSaleOnly : Bool
  levyBarOnTheseTests : Bool
  saleBarOnTheseTests : Bool
  deriving Repr,DecidableEq,ToJson
def small (use : Usage) (levy : Nat) :=
   [.principal,.ownSecondResidence,.residentialOther].contains use && levy≤5000
def levyTests (us : Bool) (use : Usage) (r : Seizure) : Screening :=
  let rights := TraderRights.treatment r.procedure
  let clear := rights.satisfiesPreliminaryRule && !rights.levySuspendedHere
  let comparison := if us then r.fairMarketValue else r.liabilityForLevy
  let excess := decide (r.costsOfSale>comparison)
  let check := r.liabilityVerified && r.costAnalysisCompleted && r.equityEnoughAfterExpenses && r.alternativesInvestigated
  let protectedHome := small use r.amountOfLevy
  let business := use != .businessOnly || r.businessApprovalBySpecifiedOfficerAndOtherAssetsInadequate || r.procedure.jeopardy
  let home := use==.principal
  let court := r.writtenJudicialAuthorizationAtRelevantStage
  let barred := !clear || !check || (us && excess) || protectedHome || !business || (us && home && !court)
  ⟨protectedHome,clear,check,excess,business,us && home,!us && home,barred,barred || (!us && home && !court)⟩
theorem still_protected (us : Bool) (r : Seizure) (s : r.amountOfLevy ≤ 5000) :
    (levyTests us .principal r).levyBarOnTheseTests = true := by
  simp [levyTests,small,s]
theorem no_order (r : Seizure) (absent : !r.writtenJudicialAuthorizationAtRelevantStage) :
    (levyTests true .principal r).levyBarOnTheseTests = true ∧
    (levyTests false .principal r).saleBarOnTheseTests = true := by
  simp at absent; simp [levyTests,absent]
def danger : Article "US:6331" := ⟨onFacts (fun q : Usage × Seizure => levyTests true q.1 q.2)⟩
def homeException : Article "US:6334" := ⟨danger.rule⟩
def stateWarrant : Article "CA:19236" := ⟨onFacts (fun q : Usage × Seizure => levyTests false q.1 q.2)⟩
structure Orders where
  asset : Usage
  us : Seizure
  ca : Seizure
  individualTaxExclusiveUseOtherExceptionsAndStatutoryRequirementsChecked : Bool
  deriving Repr,ToJson,FromJson
structure Bars where
  us : Screening
  ca : Screening
  deriving Repr,DecidableEq,ToJson
def protect (p : Orders) : Except String Bars := do
  if !p.individualTaxExclusiveUseOtherExceptionsAndStatutoryRequirementsChecked ||
      !p.us.procedure.federal || p.ca.procedure.federal ||
      p.us.amountOfLevy==0 || p.ca.amountOfLevy==0 then
    throw "Use separate verified facts, exclusive asset use and income-tax warrant only."
  let _ ← TraderRights.processLevy p.us.procedure
  let _ ← TraderRights.processLevy p.ca.procedure
  return ⟨levyTests true p.asset p.us,levyTests false p.asset p.ca⟩
def orders (use : Usage) (levy : Nat) (court approved pending : Bool) : Orders :=
  let e := fun federal => Seizure.mk levy 8000 true 1500 270000 true true true court approved
                (TraderRights.reviewed federal !pending)
  ⟨use,e true,e false,true⟩
end TaxLaw.DueProcess
