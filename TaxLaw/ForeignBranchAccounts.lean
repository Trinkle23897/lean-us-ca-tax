import TaxLaw.CompanyBusinessTests
import TaxLaw.BranchReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open International (NetEquity BranchDuties PriorYear)
structure BranchResidence where
  incomeTreatyAndResident : Bool
  disqualifyingValueBP : Nat
  disqualifyingPaymentsBP : Nat
  privatelyOwnedDocumented : Bool
  tradedHome : Bool := false
  ownedEntirelyByTradedHomeCompany : Bool := false
  ownedEntirelyByDomesticCompany : Bool := false
  domesticParentPublicUS : Bool := false
  activeBusinessTestForAllRelevantIncome : Bool := false
  ruling : Bool := false
  lobMet : Bool := false
  lobEffectiveOrAmendedAfter1986 : Bool := false
  deriving Repr, ToJson, FromJson
def branchOwnershipRoute (x : BranchResidence) :=
  x.disqualifyingValueBP < 5000 && x.disqualifyingPaymentsBP < 5000 && x.privatelyOwnedDocumented
def publicBranchRoute (x : BranchResidence) :=
  x.tradedHome || x.ownedEntirelyByTradedHomeCompany ||
    (x.ownedEntirelyByDomesticCompany && x.domesticParentPublicUS)
def eligibleBranchTreaty (x : BranchResidence) :=
  x.incomeTreatyAndResident && x.lobMet &&
    (x.lobEffectiveOrAmendedAfter1986 || branchOwnershipRoute x || publicBranchRoute x ||
       x.activeBusinessTestForAllRelevantIncome || x.ruling)
def branchResidenceValid (x : BranchResidence) :=
  x.disqualifyingValueBP ≤ 10000 && x.disqualifyingPaymentsBP ≤ 10000

inductive ECEPOrigin where
  | ordinaryECI | exemptTraffic883 | oldFSC | realtyStock897 | relatedInsurance | election882e
  deriving DecidableEq, Repr, ToJson, FromJson
structure BranchBook where
  origin : ECEPOrigin
  earningsBeforeDistributions : Int
  openingAssets : Nat
  openingLiabilities : Nat
  closingAssets : Nat
  closingLiabilities : Nat
  deriving Repr, ToJson, FromJson
structure BranchAccounts where
  foreignCorporation : Bool := true
  internationalOrganization : Bool := false
  usBusinessOrDeemedECI : Bool := true
  past : List PriorYear
  books : List BranchBook
  allocableInterest : Nat
  domesticDeemedBranchInterest : Nat
  interestExcludedByRegulation : Nat
  residence : BranchResidence
  branchProfitRateBP : Option Nat
  whollyOwnedDividendRateBP : Nat
  excessInterestRateBP : Nat
  otherPayerTreatyTermsMet : Bool := false
  foreignCorporateRecipient : Option BranchResidence := none
  dividend861a2BFromThisYear : Nat := 0
  subjectToBranchTaxAfterTreaty : Bool
  -- One uniform rate for all relevant assets, businesses and vintages.
  -- Confirm Treas. Reg. §§1.884-1(g)(2), -4 and -5, including prior
  -- qualified years, local trade and all stock/base-erosion requirements.
  completeHistoryUniformRatesAndAllRegulatoryAdjustmentsVerified : Bool
  deriving Repr, ToJson, FromJson
def originAmounts (x : BranchAccounts) (source : ECEPOrigin) :=
  x.books.filter (·.origin == source)
def currentECEP (x : BranchAccounts) (source : ECEPOrigin) :=
  ((originAmounts x source).map (·.earningsBeforeDistributions)).sum
def branchEquity (books : List BranchBook) (start : Bool) : Int :=
  let net := fun (b : BranchBook) =>
    if start then (b.openingAssets:Int)-b.openingLiabilities else (b.closingAssets:Int)-b.closingLiabilities
  (books.map net).sum
def branchRelief (x : BranchAccounts) :=
  eligibleBranchTreaty x.residence && x.otherPayerTreatyTermsMet
def branchBasis884 (x : BranchAccounts) : NetEquity :=
  let selected := originAmounts x .ordinaryECI
  let treaty := branchRelief x
  let rate := if treaty then x.branchProfitRateBP.getD x.whollyOwnedDividendRateBP else 3000
  ⟨x.past,currentECEP x .ordinaryECI,branchEquity selected true,branchEquity selected false,
    if x.usBusinessOrDeemedECI then x.allocableInterest else 0,
    x.domesticDeemedBranchInterest,treaty,rate,if treaty then x.excessInterestRateBP else 3000⟩
def branchBooksValid (x : BranchAccounts) :=
  x.completeHistoryUniformRatesAndAllRegulatoryAdjustmentsVerified &&
    branchResidenceValid x.residence && x.foreignCorporateRecipient.all branchResidenceValid &&
    x.branchProfitRateBP.all (· ≤ 3000) && x.whollyOwnedDividendRateBP ≤ 3000 &&
    x.excessInterestRateBP ≤ 3000 &&
    (x.subjectToBranchTaxAfterTreaty || (branchBasis884 x).branchRateBP == 0)
def branchDue (x : BranchAccounts) : Option BranchDuties :=
  if !x.foreignCorporation || x.internationalOrganization then some ⟨0,0,0,0,0,0⟩
  else if branchBooksValid x then some (International.branchTaxes (branchBasis884 x)) else none

def foreignBranchBalance (unqualified : Nat) : BranchAccounts :=
  {past := [⟨50000,10000⟩], books := [⟨.ordinaryECI,100000,185000,25000,270000,40000⟩,
     ⟨.realtyStock897,80000,220000,0,0,0⟩], allocableInterest := 6000,
   domesticDeemedBranchInterest := 4000, interestExcludedByRegulation := 0,
   residence := {incomeTreatyAndResident := true, disqualifyingValueBP := unqualified,
                 disqualifyingPaymentsBP := 2000,privatelyOwnedDocumented := true,lobMet := true},
   branchProfitRateBP := none,whollyOwnedDividendRateBP := 500,excessInterestRateBP := 1000,
   otherPayerTreatyTermsMet := true,subjectToBranchTaxAfterTreaty := true,
   completeHistoryUniformRatesAndAllRegulatoryAdjustmentsVerified := true}

theorem excluded_branch_book (x : BranchAccounts) (book : BranchBook) (h : book.origin ≠ .ordinaryECI) :
    branchBasis884 {x with books := book::x.books} = branchBasis884 x := by
  simp [branchBasis884, branchRelief, currentECEP, originAmounts, h]
end TaxLaw.CorporateEarningsLaw
