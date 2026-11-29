import TaxLaw.StockRights

namespace TaxLaw.Reorg
open SourceReading Lean

/-- Rev. Rul. 59-259 and IRS Pub. 542. Apply 80% by count to
    each class of nonvoting shares, not to total share value. -/
def controls (vote : Nat) (nonVotingBP : List Nat) :=
  vote ≥ 8000 && nonVotingBP.all (· ≥ 8000)

structure Preferred where
  preferredWithoutSignificantGrowth : Bool
  putsMandatoryRepurchaseOrLikelyCall : Bool
  exercisableFirst20Years : Bool
  remoteContingency : Bool
  incapacityOrDeathOnly : Bool
  involvesReadilyTradableGroupOrPlan : Bool
  serviceCompensationExitOnly : Bool
  rateTiedToInterestCommoditiesOrIndex : Bool
  deriving Repr, ToJson, FromJson

def nonqualified (p : Preferred) := p.preferredWithoutSignificantGrowth &&
  (p.rateTiedToInterestCommoditiesOrIndex ||
    (p.putsMandatoryRepurchaseOrLikelyCall && p.exercisableFirst20Years && !p.remoteContingency &&
    (!p.incapacityOrDeathOnly || p.involvesReadilyTradableGroupOrPlan) && !p.serviceCompensationExitOnly))

structure Incorporator where
  allTransferorsVoteAfter : Nat
  shareFractionEachOtherClass : List Nat
  contributionRecognizedAsProperty : Bool
  investmentCompanyDiversificationOrBankruptcyException : Bool
  ordinaryStockValue : Nat
  preferred : Option (Preferred × Nat)
  cashOrOtherConsideration : Nat
  deriving Repr, ToJson, FromJson

def badStock (x : Incorporator) :=
  (x.preferred.map (fun p => if nonqualified p.1 then p.2 else 0)).getD 0
def goodStock (x : Incorporator) :=
  x.ordinaryStockValue + (x.preferred.map Prod.snd).getD 0 - badStock x
def reaches (x : Incorporator) := controls x.allTransferorsVoteAfter x.shareFractionEachOtherClass &&
  x.contributionRecognizedAsProperty && !x.investmentCompanyDiversificationOrBankruptcyException &&
    goodStock x > 0
def boot (x : Incorporator) := x.cashOrOtherConsideration + badStock x

theorem vote_alone (x : Incorporator) (a : Nat) (one : a ∈ x.shareFractionEachOtherClass)
    (low : a < 8000) : reaches x = false := by
  have h : x.shareFractionEachOtherClass.all (· ≥ 8000) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have := (List.all_eq_true.mp h) a one
    simp at this; omega
  simp [reaches,controls,h]

def forShares : Article "US:351" := ⟨direct (fun i : Incorporator × Nat => reaches i.1)
  (fun i => min i.2 (boot i.1))⟩

structure Assumed where
  recourseAgreedAndExpected : Nat
  nonrecourse : Nat
  otherPayerAgreedAndExpected : Nat
  nontransferredAlsoSecuringFMV : Nat
  paymentDeductibleOr736a : Nat
  deductibleThatCreatedBasis : Nat
  taxAvoidanceOrNoBusinessPurpose : Bool
  deriving Repr, ToJson, FromJson

def liability (l : Assumed) := l.recourseAgreedAndExpected +
  (l.nonrecourse - min l.otherPayerAgreedAndExpected l.nontransferredAlsoSecuringFMV)

def excludedDebt (l : Assumed) := l.paymentDeductibleOr736a-l.deductibleThatCreatedBasis

def excessDebt (l : Assumed) (basis : Nat) :=
  if l.taxAvoidanceOrNoBusinessPurpose then (liability l,0)
  else (0,liability l-excludedDebt l-basis)

def obligations : Article "US:357" := ⟨direct (fun _ => true)
  (fun i : Assumed × Nat => excessDebt i.1 i.2)⟩

theorem not_twice (l : Assumed) (cost : Nat) :
    (excessDebt l cost).1 = 0 ∨ (excessDebt l cost).2 = 0 := by
  unfold excessDebt; split <;> simp

def replacementCost (original boot liability income loss exemptDebt fmv : Nat) (businessAlsoMoved : Bool) :=
  let basis := original+income-boot-liability-loss
  if businessAlsoMoved then basis else basis-min (basis-fmv) exemptDebt

structure NewCost where
  original : Nat
  moneyAndOtherFMV : Nat
  assumed : Nat
  dividendPlusOtherGain : Nat
  recognizedLoss : Nat
  remainingLiability358h : Nat
  receivedValue : Nat
  enterpriseException : Bool

def substituted : Article "US:358" := ⟨direct (fun _ => true) (fun q : NewCost =>
  replacementCost q.original q.moneyAndOtherFMV q.assumed q.dividendPlusOtherGain
    q.recognizedLoss q.remainingLiability358h q.receivedValue q.enterpriseException)⟩

structure Costs where
  carriedStock : Nat
  stockFMV : Nat
  assetWithoutDebtGain : Nat
  assumedGain : Nat
  assetFMV : Nat
  importedNetLoss : Bool
  jointElectionToReduceStock : Bool

structure Result where
  shares : Nat
  asset : Nat
  deriving DecidableEq, Repr, ToJson

/-- Single asset and transferor. §362(d) caps increases
    attributable to assumption. Apply (e)(1) before (e)(2). -/
def limitLoss (y : Costs) : Result :=
  let old := y.assetWithoutDebtGain
  let uncut := old + min y.assumedGain (y.assetFMV-old)
  if y.importedNetLoss then ⟨y.carriedStock,y.assetFMV⟩
  else if uncut > y.assetFMV && y.jointElectionToReduceStock then
    ⟨min y.stockFMV y.carriedStock,uncut⟩
  else ⟨y.carriedStock,min y.assetFMV uncut⟩

def receivingCompany : Article "US:362" := ⟨direct (fun _ => true) limitLoss⟩

theorem no_duplicated_loss (y : Costs) :
    (limitLoss y).asset ≤ y.assetFMV ∨ (limitLoss y).shares ≤ y.stockFMV := by
  unfold limitLoss; dsimp only; split
  · exact Or.inl (Nat.le_refl _)
  split
  · exact Or.inr (Nat.min_le_left _ _)
  · exact Or.inl (Nat.min_le_left _ _)

end TaxLaw.Reorg
