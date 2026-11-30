import TaxLaw.TestsForAssetTransfers
import TaxLaw.ClaimsAssumedAtExchange
import TaxLaw.SortedBy

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CompanyGroupLaw (ReorganizationControl InvestmentParty)

-- Group by the §1563(a) issuer group after look-through. For cash,
-- federal securities and excluded artificial positions use excluded.
structure IssuerAsset where
  value : Nat
  securityGroup : Option Nat
  investment : Bool
  excluded : Bool := false
  deriving Repr, ToJson, FromJson
structure PartyPortfolio where
  ricOrReit : Bool := false
  otherInvestmentCompany : Bool := false
  sameOwnersAndProportions : Bool := false
  afterSubsidiaryAttribution : List IssuerAsset := []
  afterFundAttribution : Option (List IssuerAsset) := none
  classifiedBeforeTransaction : Bool
  deriving Repr, ToJson, FromJson

def value368 (assets : List IssuerAsset) := (assets.map (·.value)).sum
def groupedExposure (assets : List IssuerAsset) :=
  let ids := (assets.filterMap (·.securityGroup)).eraseDups
  let values := ids.map fun n => value368 (assets.filter (·.securityGroup == some n))
  (SortedBy.oldest id values).reverse
def partyTotals (p : PartyPortfolio) (k : Reorg.Kind) (concentration : Bool) : InvestmentParty :=
  let raw := if concentration then p.afterFundAttribution.getD p.afterSubsidiaryAttribution
             else p.afterSubsidiaryAttribution
  let items := raw.filter (!·.excluded)
  let exposures := groupedExposure items
  ⟨k,p.ricOrReit,p.otherInvestmentCompany,p.sameOwnersAndProportions,value368 items,
    value368 (items.filter (·.securityGroup.isSome)),value368 (items.filter (·.investment)),
    exposures.headD 0,(exposures.take 5).sum,false,false⟩

-- The subsidiary look-through for (iii) and the fund look-through
-- for (ii) can produce different asset denominators.
def losesReorganization (p : PartyPortfolio) (k : Reorg.Kind) : Option Bool := do
  if k == .recapE then return false
  guard p.classifiedBeforeTransaction
  if !p.otherInvestmentCompany || p.sameOwnersAndProportions || p.ricOrReit then return false
  let screen := partyTotals p k false
  guard (CompanyGroupLaw.ratedAssets screen)
  if !CompanyGroupLaw.investmentCompany screen then return false
  let concentration := partyTotals p k true
  guard (CompanyGroupLaw.ratedAssets concentration)
  return !CompanyGroupLaw.diversifiedAssets concentration

inductive CourtForum where
  | none | title11 | similarJudicial | similarAgency581or591
  deriving Repr, ToJson, FromJson, DecidableEq
structure ReorganizationCourt where
  forum : CourtForum := .none
  jurisdictionOfParty : Bool := false
  pursuantToApprovedPlan : Bool := false
  noFormerShareholderReceivesForStock : Bool := false
  debtExchangedForParentVotes : Nat := 0
  totalDebtValue : Nat := 0
  deriving Repr, ToJson, FromJson
def courtApproved (x : ReorganizationCourt) :=
  x.forum != .none && x.jurisdictionOfParty && x.pursuantToApprovedPlan
def debtForParent (x : ReorganizationCourt) :=
  x.forum != .none && x.noFormerShareholderReceivesForStock &&
  Elections.eighty ⟨x.debtExchangedForParentVotes,x.totalDebtValue⟩

inductive ParentMergerRelief where
  | direct | forward | reverse
  deriving Repr, ToJson, FromJson, DecidableEq
structure ParentShares where
  reliesOn : ParentMergerRelief := .direct
  controllingPartyAtRequiredTime : Bool := false
  usesAcquirerStock : Bool := false
  statutoryIfMergedIntoController : Bool := false
  survivorKeepsBothSubstantiallyAllExceptParentStockDistributed : Bool := false
  exchangedSurvivorForParentVotes : ReorganizationControl := ⟨⟨0,1⟩,[]⟩
  deriving Repr, ToJson, FromJson
def permitsParentShares (p : ParentShares) (x : ReorganizationCourt) (court all : Bool) :=
  match p.reliesOn with
  | .direct => true
  | .forward => p.controllingPartyAtRequiredTime && all && !p.usesAcquirerStock &&
        (court || p.statutoryIfMergedIntoController)
  | .reverse => !court && p.controllingPartyAtRequiredTime &&
      p.survivorKeepsBothSubstantiallyAllExceptParentStockDistributed &&
      (CompanyGroupLaw.control368 p.exchangedSurvivorForParentVotes == some true || debtForParent x)

def portfolioSplit (related : Bool) : PartyPortfolio :=
  let second := if related then 1 else 2
  let others := (List.range 8).map fun i => IssuerAsset.mk 25 (some (i+3)) true false
  {otherInvestmentCompany := true, classifiedBeforeTransaction := true,
   afterSubsidiaryAttribution :=
     [⟨200,some 1,true,false⟩,⟨100,some second,true,false⟩,⟨500,none,true,false⟩,⟨1000,none,true,true⟩]++others}
theorem controller_combines_issuers :
    losesReorganization (portfolioSplit false) .stockB = some false ∧
    losesReorganization (portfolioSplit true) .stockB = some true ∧
    losesReorganization (portfolioSplit true) .recapE = some false ∧
    losesReorganization {portfolioSplit true with sameOwnersAndProportions := true} .stockB = some false :=
  by decide +kernel
def bankruptcyVoting (value : Nat) : ReorganizationCourt :=
  ⟨.title11,true,true,true,value,10000⟩
def reverseParent : ParentShares :=
  {reliesOn := .reverse, controllingPartyAtRequiredTime := true,
   survivorKeepsBothSubstantiallyAllExceptParentStockDistributed := true}
theorem reverse_creditors_eighty :
    permitsParentShares reverseParent (bankruptcyVoting 8000) false true ∧
    ¬permitsParentShares reverseParent (bankruptcyVoting 7999) false true ∧
    ¬permitsParentShares reverseParent
      {bankruptcyVoting 8000 with noFormerShareholderReceivesForStock := false} false true :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
