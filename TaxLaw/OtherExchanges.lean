import TaxLaw.BasisChanges
import TaxLaw.StateGains

namespace TaxLaw.Disposition
open SourceReading

inductive OwnStock where
  | moneyOrProperty | optionBuySellLapseOrAcquisition | securitiesFutureBuySell | outside
  deriving DecidableEq

def ownShare (ca : Bool) := direct (fun x : OwnStock => x != .outside)
  (fun _ => (0, if ca then "basis §§24552–24554" else "basis §362"))

def issued : Article "US:1032" := ⟨ownShare false⟩
def caIssued : Article "CA:24942" := ⟨ownShare true⟩

-- Classify with §1035(b) and the applicable insured, insurance
-- company and life-expectancy requirements. LTC rider alone
-- does not disqualify a federal annuity or life insurance contract.
inductive Policy where | life | endowment | annuity | qualifiedLongTermCare
  deriving DecidableEq

def exchangeable (old new : Policy) (payNoLater : Bool) : Bool :=
  match old, new with
  | .life, _ | _, .qualifiedLongTermCare => true
  | .endowment, .endowment => payNoLater
  | .endowment, .annuity | .annuity, .annuity => true
  | _,_ => false

structure Insurance where
  old : Policy
  new : Policy
  regularPaymentsNoLater : Bool
  foreignBarByRegulation : Bool
  e : Economics

def insurable (x : Insurance) := exchangeable x.old x.new x.regularPaymentsNoLater && !x.foreignBarByRegulation
def policies : Article "US:1035" := ⟨direct insurable (fun p => compute p.e true)⟩

theorem direction_matters (whenPay : Bool) :
    exchangeable .life .annuity whenPay = true ∧ exchangeable .annuity .life whenPay = false ∧
    exchangeable .endowment .endowment whenPay = whenPay := ⟨rfl,rfl,rfl⟩

-- The CA exclusion is for the specific PPA amendment only.
def no844 : Article "CA:18037.5" := ⟨direct (fun isPL109280s844 : Bool => isPL109280s844) (fun _ => false)⟩
def company844 : Article "CA:24950.5" := ⟨no844.rule⟩

inductive Class where | common | preferred | nonqualified351g | other
  deriving DecidableEq
def shareClass (old new : Class) (sameIssuer : Bool) :=
  sameIssuer && (old == .common || old == .preferred) && old == new

def shares : Article "US:1036" := ⟨direct (fun x : Class × Class × Bool × Economics =>
  shareClass x.1 x.2.1 x.2.2.1) (fun x => compute x.2.2.2 true)⟩

structure Obligation where
  surrenderedToUSChapter31BothWithRegulations : Bool
  e : Economics
  nontransferable454 : Bool
  transferableBothAndOldIssuedAtLeastPar : Bool
  redemptionAtExchange : Nat
  oldIssue : Nat
  paidIn : Nat

def treasury (o : Obligation) :=
  let price := if o.nontransferable454 then some (o.redemptionAtExchange+o.paidIn)
    else if o.transferableBothAndOldIssuedAtLeastPar then some (o.oldIssue+o.paidIn) else none
  (compute o.e true,price,if o.nontransferable454 then some (o.redemptionAtExchange-o.oldIssue) else none,
    "later recognition retains surrendered status under referenced §1271(c)(2)")

def obligations : Article "US:1037" :=
  ⟨direct Obligation.surrenderedToUSChapter31BothWithRegulations treasury⟩

structure Repossession where
  sellerSecuredBySameRealAndReacquiredInSatisfaction : Bool
  recognizedSellerUnder691Regulation : Bool
  yearStart : Nat
  receiptsOtherThanBuyerDebt : Nat
  alreadyIncludedGain : Nat
  reacquiringCost : Nat
  originalNetSellingPrice : Nat
  originalBasis : Nat
  residualDebtBasis : Nat
  priorBadDebt : Nat
  deduction691cButForThisRule : Nat
  original121ExclusionAndResoldWithinYear : Bool

def regained (caCompany : Bool) (p : Repossession) :=
  let g := p.receiptsOtherThanBuyerDebt-p.alreadyIncludedGain
  if p.yearStart ≤ (if caCompany then 19641231 else 19640902) then g else
    min g (p.originalNetSellingPrice - p.originalBasis - p.alreadyIncludedGain-p.reacquiringCost)

inductive SellerResult where
  | combineOriginal121Sale
  | reacquired (gain restoredBadDebt propertyBasis remainingDebtBasis : Nat)
  deriving DecidableEq

def repossessionTerms (ca : Bool) (p : Repossession) :=
  if !ca && p.original121ExclusionAndResoldWithinYear then SellerResult.combineOriginal121Sale
  else
    let g := regained ca p
    let added := if !ca && p.recognizedSellerUnder691Regulation then p.deduction691cButForThisRule else 0
    .reacquired g p.priorBadDebt (p.residualDebtBasis+p.priorBadDebt+g+p.reacquiringCost+added) 0

def sellerRule (ca : Bool) := direct (fun x : Repossession =>
  x.sellerSecuredBySameRealAndReacquiredInSatisfaction || (!ca && x.recognizedSellerUnder691Regulation))
  (repossessionTerms ca)

def reacquired : Article "US:1038" := ⟨sellerRule false⟩
def reacquiredCompany : Article "CA:24952" := ⟨sellerRule true⟩

theorem regained_limit (ca : Bool) (x : Repossession) (recent : x.yearStart ≥ 19650101) :
    regained ca x ≤ x.receiptsOtherThanBuyerDebt-x.alreadyIncludedGain ∧
      regained ca x ≤ x.originalNetSellingPrice-x.originalBasis-x.alreadyIncludedGain-x.reacquiringCost := by
  unfold regained; cases ca <;> dsimp <;> split <;> omega

structure Ground where
  taxYearEnds : Nat
  assignableWithoutConsent : Bool
  termWithOptionsExceeds15 : Bool
  statutoryRightToRedeemWholeAtDeterminablePrice : Bool
  primarilySecurity : Bool
  createdByHolderAtTransferBeforeOrOn04101963 : Bool
  considered : Option Nat
  priorBasis : Nat

def asMortgage (g : Ground) := g.taxYearEnds > 19630410 && g.assignableWithoutConsent &&
  g.termWithOptionsExceeds15 && g.statutoryRightToRedeemWholeAtDeterminablePrice && g.primarilySecurity

def ground : Article "US:1055" := ⟨direct asMortgage (fun p =>
  ("Treat rent and burden as mortgage; see §163(c)", if p.createdByHolderAtTransferBeforeOrOn04101963
    then some (p.considered.getD p.priorBasis) else none))⟩

structure Loan where
  security1236cAndEitherCoveredExchange : Bool
  identicalReturn : Bool
  substituteAllDistributions : Bool
  riskOrOpportunityReduced : Bool
  meetsFurtherRegulations : Bool
  basis : Nat

def lends (s : Loan) := s.security1236cAndEitherCoveredExchange && s.identicalReturn &&
  s.substituteAllDistributions && !s.riskOrOpportunityReduced && s.meetsFurtherRegulations

def securitiesLoan : Article "US:1058" := ⟨direct lends (fun s => (0,s.basis))⟩

theorem no_hedged_loan (v : Loan) (risk : v.riskOrOpportunityReduced) :
    lends v = false := by simp [lends,risk]

structure Customs where
  entryForConsumptionOrRegulatoryImport : Bool
  related482 : Bool
  costsInBoth : Nat
  correspondingCustomsAmount : Nat
  unrelatedCost : Nat

def costAllowed (x : Customs) := x.unrelatedCost + min x.costsInBoth x.correspondingCustomsAmount

def importedCosts : Article "US:1059A" :=
  ⟨direct (fun x => x.entryForConsumptionOrRegulatoryImport && x.related482) costAllowed⟩

theorem only_overlap (p : Customs) : costAllowed p ≥ p.unrelatedCost ∧
    costAllowed p - p.unrelatedCost ≤ p.correspondingCustomsAmount := by unfold costAllowed; omega

structure Allocation where
  transferBusinessCostBasisIgnoring1031Portion : Bool
  partnershipTransferOrDistribution : Bool
  section755Applies : Bool
  writtenAllocationOrValues : Bool
  secretaryRejected : Bool
  section318AttributedImmediatelyBeforePPM : Nat
  equityTransferWithOwnerOrRelatedAgreement : Bool

def allocationRules (x : Allocation) :=
  let p := x.partnershipTransferOrDistribution
  let active := x.transferBusinessCostBasisIgnoring1031Portion || p
  (active,p,active && x.writtenAllocationOrValues && !x.secretaryRejected,
    if p then x.section755Applies else active,
    x.equityTransferWithOwnerOrRelatedAgreement && x.section318AttributedImmediatelyBeforePPM ≥ 100000)

-- Fields respectively: allocate under §338(b)(5), limited to
-- §197 for §755, agreement binds BOTH, report §197 allocation,
-- modifications and required data, owner & transferee report (§6721).
def assetTransfers : Article "US:1060" := ⟨direct (fun _ => true) allocationRules⟩
def vessels : Article "US:1063" := ⟨direct (fun _ : Bool => true)
  (fun obsolete => if obsolete then "46 USC §57307" else "46 USC ch.533")⟩

inductive CompanyOrigin where
  | earlier (x : FormerBasis)
  | corporate1954 (basis25071def : Bool) (date amount : Nat)
  | rightsBefore1955 (date amountUnder25071m : Nat)

def earlierCompany : CompanyOrigin → Option Nat
  | .earlier q =>
    if (q.fromAct == .act1932 && former false q) ||
        (q.fromAct == .act1934 && q.acquired > 19130228 && q.startAcquisitionYear < 19370101 &&
          [6,7,8].contains q.subsection113orStateCode) then some q.prescribed else none
  | .corporate1954 ok d n => if ok && d > 19130228 then some n else none
  | .rightsBefore1955 d n => if d > 19130228 && d < 19550101 then some n else none

def earlierState : Article "CA:24962" := ⟨direct (fun _ => true) earlierCompany⟩
def valuation1913 : Article "CA:24963" := ⟨marchValue.rule⟩
def share303c : Article "CA:24965" := ⟨fannie.rule⟩ -- use §24343(d), not §162(d)
def controlled : Article "CA:24964" :=
  ⟨direct (fun p : Nat × Bool × Nat => p.1 > 19280101 && p.2.1) (·.2.2)⟩
-- Bool certifies taxpayer, substantially all, §24564 control and
-- realized gain or loss omitted; Nat is transferor's basis.
structure Affiliation where
  acquiredFromAffiliateDuringAffiliation : Bool
  heldAfterAffiliation : Bool
  heldDuringCoveredConsolidation : Bool
  acquiredDuringCoveredConsolidation : Bool
  year : Nat

def affiliation : Article "CA:24961" := ⟨direct (fun _ : Affiliation => true) (fun a =>
  (a.acquiredFromAffiliateDuringAffiliation && a.heldAfterAffiliation,
   a.year ≥ 1929 && a.heldDuringCoveredConsolidation,a.year ≥ 1929 && a.acquiredDuringCoveredConsolidation))⟩
-- Disregard intercompany nonrecognitions, adjust for period, or
-- set acquisition basis respectively, under the applicable regulations.

end TaxLaw.Disposition
