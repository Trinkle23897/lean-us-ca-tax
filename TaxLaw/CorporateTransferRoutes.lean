import TaxLaw.ReorganizationParties

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CompanyGroupLaw (ReorganizationControl control368)

inductive TransferTest where
  | ordinary | downstream | excessDebt
  deriving Repr, ToJson, FromJson, DecidableEq

-- Voting value is the FMV acquired solely for a single permitted
-- issuer's voting stock. Other consideration excludes §357(d) debt.
structure Consideration368 where
  targetProperties : Nat := 0
  acquiredForQualifyingVotes : Nat := 0
  otherValue : Nat := 0
  debt : AssumptionList := ⟨[],false,false,true⟩
  parentIssuesVotingStock : Bool := false
  deriving Repr, ToJson, FromJson
def nonvotingCost (p : Consideration368) :=
  p.otherValue+Reorg.liability (debtSchedule p.debt)
def qualifiedIssuer368 (p : Consideration368) (parent : ParentShares) :=
  !p.parentIssuesVotingStock || parent.controllingPartyAtRequiredTime

structure TransferStructure where
  test : TransferTest := .ordinary
  portfolio : PartyPortfolio
  price : Consideration368 := {}
  parent : ParentShares := {}
  court : ReorganizationCourt := {}
  regulatoryConditionsAndContinuityMet : Bool
  otherwiseStatutoryMerger : Bool := false
  stockAcquisition : Bool := false
  assetTransfer : Bool := false
  queriedCompanyAcquires : Bool := false
  substantiallyAllAcquired : Bool := false
  distributedAllIncludingPermittedLiquidatingCreditorTransfers : Bool := false
  effectiveDistributionWaiver : Bool := false
  distributesUnder354355or356 : Bool := false
  targetControlAfterStockPurchase : ReorganizationControl := ⟨⟨0,1⟩,[]⟩
  retained368 : ReorganizationControl := ⟨⟨0,1⟩,[]⟩
  retainedIgnoring355DispositionsAndIssues : Option ReorganizationControl := none
  constructiveRetained304 : Elections.Holding := ⟨⟨0,1⟩,⟨0,1⟩⟩
  recapitalization : Bool := false
  mereFormChange : Bool := false
  relatedStepReorganizationWithControllerParty : Bool := false
  downstreamToControlled : Bool := false
  concurrent332or351 : Bool := false
  deriving Repr, ToJson, FromJson

def retainedClasses (t : TransferStructure) :=
  t.retainedIgnoring355DispositionsAndIssues.getD t.retained368
def verified368 (t : TransferStructure) :=
  let p := t.price
  validAssumptions p.debt &&
    (!t.assetTransfer || p.acquiredForQualifyingVotes+nonvotingCost p ≤ p.targetProperties) &&
    t.court.debtExchangedForParentVotes ≤ t.court.totalDebtValue &&
    (control368 t.parent.exchangedSurvivorForParentVotes).isSome &&
    (control368 (retainedClasses t)).isSome && (control368 t.targetControlAfterStockPurchase).isSome &&
    CompanyGroupLaw.sharesOK t.constructiveRetained304

def plan368 (t : TransferStructure) (k : Reorg.Kind) (fails : Bool) : Reorg.Plan :=
  let p := t.price
  let all := t.assetTransfer && t.substantiallyAllAcquired
  let votes := if qualifiedIssuer368 p t.parent then p.acquiredForQualifyingVotes else 0
  let d := t.assetTransfer && t.distributesUnder354355or356
  let merger := t.otherwiseStatutoryMerger && permitsParentShares t.parent t.court false all
  let court := d && courtApproved t.court && permitsParentShares t.parent t.court true all
  let buys := t.stockAcquisition && votes > 0 && nonvotingCost p == 0 &&
    control368 t.targetControlAfterStockPurchase == some true
  let form := t.mereFormChange && !t.relatedStepReorganizationWithControllerParty &&
    [Reorg.Kind.mergerA,.assetsC,.controlledD,.changeF].contains k
  ⟨t.regulatoryConditionsAndContinuityMet,fails,merger,buys,all,votes > 0 && p.otherValue == 0,
   if all then votes else 0,p.targetProperties,t.distributedAllIncludingPermittedLiquidatingCreditorTransfers,
   t.effectiveDistributionWaiver,d,control368 (retainedClasses t) == some true,
   CompanyGroupLaw.subsidiaryFunds t.constructiveRetained304 == some true,
   t.recapitalization,form,court⟩

def route368 (t : TransferStructure) (k : Reorg.Kind) : Option Bool := do
  guard (verified368 t)
  let fails ← losesReorganization t.portfolio k
  CompanyGroupLaw.classifyForm ⟨k,plan368 t k fails,t.test == .downstream,t.test == .excessDebt⟩

def cashC (cash debt : Nat) : TransferStructure :=
  {portfolio := {classifiedBeforeTransaction := true}, regulatoryConditionsAndContinuityMet := true,
   assetTransfer := true, substantiallyAllAcquired := true, queriedCompanyAcquires := true,
   distributedAllIncludingPermittedLiquidatingCreditorTransfers := true,
   price := ⟨1000000,1000000-cash-debt,cash,
     ⟨[⟨.recourse debt debt true false,.business,0,0,0⟩],false,false,true⟩,false⟩}
def controlOverlap (votes : Nat) : TransferStructure :=
  {cashC 0 190000 with
    distributesUnder354355or356 := true,
    constructiveRetained304 := ⟨⟨votes,10000⟩,⟨4000,10000⟩⟩}

theorem tiny_boot_changes_lien_treatment :
    route368 (cashC 0 300000) .assetsC = some true ∧
    route368 (cashC 1 300000) .assetsC = some false ∧
    route368 (cashC 1 199999) .assetsC = some true ∧
    route368 (cashC 1 200000) .assetsC = some false :=
  by decide +kernel
theorem changing_control_changes_form :
    route368 (controlOverlap 4999) .assetsC = some true ∧
    route368 (controlOverlap 5000) .assetsC = some false ∧
    route368 (controlOverlap 5000) .controlledD = some true ∧
    route368 {controlOverlap 5000 with test := .downstream} .assetsC = some true :=
  by decide +kernel
theorem court_and_form_priority :
    let d := {controlOverlap 5000 with court := bankruptcyVoting 8000}
    route368 d .courtG = some true ∧ route368 d .controlledD = some false ∧
    route368 {d with test := .excessDebt} .controlledD = some true ∧
    route368 {controlOverlap 5000 with mereFormChange := true} .controlledD = some false ∧
    route368 {controlOverlap 5000 with
      mereFormChange := true,
      relatedStepReorganizationWithControllerParty := true} .controlledD = some true :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
