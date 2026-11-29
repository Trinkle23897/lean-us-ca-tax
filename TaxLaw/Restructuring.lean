import TaxLaw.CompleteLiquidation

namespace TaxLaw.Reorg
open SourceReading Lean

inductive Kind where
  | mergerA | stockB | assetsC | controlledD | recapE | changeF | courtG
  deriving DecidableEq, Repr, FromJson, ToJson

structure Plan where
  applicableRegulatoryRequirementsIncludingContinuityAndBusinessPurpose : Bool
  disqualifyingInvestmentCompanies : Bool
  statutoryMergerQualifies : Bool
  stockForSoleQualifyingVotingStockAndControl : Bool
  substantiallyAllAssetsAcquired : Bool
  entirePriceVotingStockIgnoringAssumedDebts : Bool
  valueForVotingStockCountingAssumptionsAsMoney : Nat
  allPropertyValue : Nat
  distributesAll : Bool
  waiverForC : Bool
  assetTransferAndQualifyingDistribution : Bool
  retainedControl368 : Bool
  retainedControl304 : Bool
  recapitalization : Bool
  mereChangeOfOneCorporation : Bool
  courtPlanTransferWithDistribution : Bool

def classC (k : Plan) :=
  k.substantiallyAllAssetsAcquired && (k.distributesAll || k.waiverForC) &&
   (k.entirePriceVotingStockIgnoringAssumedDebts ||
    (k.allPropertyValue > 0 && 5*k.valueForVotingStockCountingAssumptionsAsMoney ≥ 4*k.allPropertyValue))

def classD (k : Plan) :=
  k.assetTransferAndQualifyingDistribution &&
   (if k.substantiallyAllAssetsAcquired && k.distributesAll then k.retainedControl304 else k.retainedControl368)

def kinds (k : Plan) : List Kind :=
  if !k.applicableRegulatoryRequirementsIncludingContinuityAndBusinessPurpose ||
     k.disqualifyingInvestmentCompanies then []
  else if k.courtPlanTransferWithDistribution then [.courtG]
  else if k.mereChangeOfOneCorporation then [.changeF]
  else
    let test := [(Kind.mergerA,k.statutoryMergerQualifies),(.stockB,k.stockForSoleQualifyingVotingStockAndControl),
      (.assetsC,classC k && !classD k),(.controlledD,classD k),(.recapE,k.recapitalization)]
    (test.filter Prod.snd).map Prod.fst

def forms : Article "US:368" := ⟨direct (fun _ => true) kinds⟩

theorem court_priority (k : Plan) (g : k.courtPlanTransferWithDistribution)
    (valid : k.applicableRegulatoryRequirementsIncludingContinuityAndBusinessPurpose)
    (n : !k.disqualifyingInvestmentCompanies) : kinds k = [.courtG] := by
  simp_all [kinds]

def shareholderRoute (r : Kind) (allAssets allDistributed : Bool) :=
  (r != .controlledD && r != .courtG) || (allAssets && allDistributed)

structure Securities where
  eligibleExchangePursuantToPlanOrRailroad1173 : Bool
  accruedInterestNotIncluded : Nat
  moneyAndOther : Nat
  securityExcessFairValue : Nat
  preferredChangeFairValue : Nat
  familyRecapExempt : Bool
  otherwisePermittedValue : Nat
  oldCost : Nat
  exchangeHasDividendEffect : Bool
  shareEP : Nat
  deriving Repr, FromJson, ToJson

def extra (s : Securities) := s.moneyAndOther+s.securityExcessFairValue+
  if s.familyRecapExempt then 0 else s.preferredChangeFairValue

def permitted (s : Securities) := s.otherwisePermittedValue+
  if s.familyRecapExempt then s.preferredChangeFairValue else 0

def eligibleExchange (s : Securities) :=
  s.eligibleExchangePursuantToPlanOrRailroad1173 && permitted s > 0

def stockExchange : Article "US:354" :=
  ⟨direct eligibleExchange (fun s => (s.accruedInterestNotIncluded,permitted s,extra s))⟩

structure Receipt where
  interest : Nat
  moneyEqual : Nat
  asDividend : Nat
  exchangeGain : Nat
  exchangedCost : Nat
  deriving DecidableEq, Repr, ToJson

def consideration (s : Securities) : Receipt :=
  let other := extra s
  let gain := min other (permitted s+other-s.oldCost)
  let dividend := if s.exchangeHasDividendEffect then min gain s.shareEP else 0
  ⟨s.accruedInterestNotIncluded,other,dividend,gain-dividend,s.oldCost+gain-other⟩

inductive Arrangement where
  | exchange (s : Securities)
  | distribution355 (extraAmount : Nat)

def additionalValue : Article "US:356" := ⟨direct
   (fun p : Arrangement => match p with | .exchange s => eligibleExchange s | _ => true)
   (fun p => match p with
   | .exchange s => Sum.inl (consideration s)
   | .distribution355 m => Sum.inr ("301",m))⟩

theorem boot_ceiling (s : Securities) :
    let q := consideration s
    q.asDividend+q.exchangeGain ≤ extra s ∧ q.asDividend ≤ s.shareEP ∧
    q.exchangedCost+q.moneyEqual = s.oldCost+q.asDividend+q.exchangeGain := by
  unfold consideration; dsimp only; split <;> omega

structure CorporateExchange where
  partyToReorganizationActingPursuantToPlan : Bool
  exchangePositiveGain : Nat
  nonStockConsideration : Nat
  distributedToOwners : Nat
  toCreditors : Nat
  divisiveD : Bool
  basisNetOfAssumedLiabilities : Nat
  additionalUnqualifiedDistributedAppreciation : Nat

def corporateReorg (e : CorporateExchange) :=
  let creditors := if e.divisiveD then min e.toCreditors e.basisNetOfAssumedLiabilities else e.toCreditors
  min e.exchangePositiveGain (e.nonStockConsideration-e.distributedToOwners-creditors) +
    e.additionalUnqualifiedDistributedAppreciation

def companyExchange : Article "US:361" :=
  ⟨direct CorporateExchange.partyToReorganizationActingPursuantToPlan corporateReorg⟩

inductive Reader where | issuer | commissioner | holder (qualifyingDisclosure : Bool)
def bound : Reader → Bool
  | .issuer => true | .commissioner => false | .holder disclosed => !disclosed
def debtOrEquity : Article "US:385" := ⟨direct (fun _ => true) bound⟩

end TaxLaw.Reorg
