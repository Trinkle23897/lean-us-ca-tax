import TaxLaw.DividendDeductionScreens
import TaxLaw.FounderReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

inductive RepurchaseRight where
  | holderPut | issuerObligation | issuerCall
  deriving Repr, FromJson, ToJson, DecidableEq
structure RepurchaseTerm where
  kind : RepurchaseRight
  earliest : Date
  issuerOrPersonRelated267bOr707b : Bool
  likelyAtIssue : Bool := false
  remoteAtIssue : Bool := false
  deathDisabilityOrIncapacityOnly : Bool := false
  reasonableServiceCompensationAndSeparationOnly : Bool := false
  deriving Repr, FromJson, ToJson
structure PreferenceIssue where
  issued : Date
  limitedAndPreferredIgnoringUnlikelyExcess : Bool
  meaningfulSignificantParticipation : Bool
  variableByRateCommodityOrIndex : Bool
  acquiredOrRelinquishedGroupTraded : Bool := false
  plannedGroupTrading : Bool := false
  repurchases : List RepurchaseTerm := []
  deriving Repr, FromJson, ToJson

def preferredIssue (i : PreferenceIssue) :=
  i.limitedAndPreferredIgnoringUnlikelyExcess && !i.meaningfulSignificantParticipation
def firstTwenty (i : PreferenceIssue) (t : RepurchaseTerm) :=
  i.issued.stamp ≤ t.earliest.stamp && t.earliest.stamp < (ISO.afterMonths i.issued 240).stamp
def tradedIssuers (i : PreferenceIssue) := i.acquiredOrRelinquishedGroupTraded || i.plannedGroupTrading
def repurchaseParty (t : RepurchaseTerm) :=
  t.issuerOrPersonRelated267bOr707b && (t.kind != .issuerCall || t.likelyAtIssue)
def exceptedRight (i : PreferenceIssue) (t : RepurchaseTerm) :=
  (t.deathDisabilityOrIncapacityOnly && !tradedIssuers i) ||
    t.reasonableServiceCompensationAndSeparationOnly
def countedRight (i : PreferenceIssue) (t : RepurchaseTerm) :=
  repurchaseParty t && firstTwenty i t && !t.remoteAtIssue && !exceptedRight i t
-- Collapse the exercise conditions only after testing each right.
-- A remote early right and a nonremote late one cannot combine.
def terms351 (i : PreferenceIssue) : Reorg.Preferred :=
  ⟨preferredIssue i, i.repurchases.any (countedRight i), true, false, false, false, false,
    i.variableByRateCommodityOrIndex⟩
def badPreference (i : PreferenceIssue) := Reorg.nonqualified (terms351 i)
def admissibleTerms (i : PreferenceIssue) :=
  i.issued.valid && (ISO.afterMonths i.issued 240).valid &&
    i.repurchases.all (fun t => t.earliest.valid && i.issued.stamp ≤ t.earliest.stamp)
def putTerm (y m d : Nat) : RepurchaseTerm :=
  {kind := .holderPut, earliest := ⟨y,m,d⟩,issuerOrPersonRelated267bOr707b := true}
def initialPreference : PreferenceIssue :=
  ⟨⟨2025,6,15⟩,true,false,false,false,false,[putTerm 2045 6 14]⟩
theorem independent_terms :
    badPreference initialPreference ∧
    ¬badPreference {initialPreference with
      repurchases := [{putTerm 2032 6 1 with remoteAtIssue := true},putTerm 2045 6 15]} ∧
    badPreference {initialPreference with repurchases := [],variableByRateCommodityOrIndex := true} :=
  by decide +kernel
theorem trading_and_death :
    let p := {initialPreference with
      repurchases := [{putTerm 2032 6 1 with deathDisabilityOrIncapacityOnly := true}]}
    ¬badPreference p ∧ badPreference {p with plannedGroupTrading := true} := by decide +kernel

inductive InvestmentKind where
  | money | stockDebtOrDerivative | currency | fundOrConvertibleInterest | preciousMetal
  | substantiallyAllListed | partlyListed | designated | other
  deriving Repr, FromJson, ToJson, DecidableEq
structure InvestmentPosition where
  kind : InvestmentKind
  value : Nat
  heldForInvestment : Bool
  exemptByRegulation : Bool := false
  metalInActiveTrade : Bool := false
  attributedByRegulation : Nat := 0
  deriving Repr, FromJson, ToJson
-- Use the statutory expansion in §351(e)(1), including money and
-- nonmarketable stock. The positions reflect subsidiary look-through
-- and any change of circumstances under a pre-existing plan.
def countedInvestment (p : InvestmentPosition) :=
  if !p.heldForInvestment || p.exemptByRegulation then 0 else
    match p.kind with
    | .other => 0
    | .preciousMetal => if p.metalInActiveTrade then 0 else p.value
    | .partlyListed => min p.value p.attributedByRegulation
    | _ => p.value
structure InvestmentsAfterTransfer where
  ricOrReit : Bool
  diversifiesAfterPlansAndPortfolioExceptions : Bool
  positions : List InvestmentPosition
  deriving Repr, FromJson, ToJson
def totalPositions (i : InvestmentsAfterTransfer) := (i.positions.map (·.value)).sum
def eligiblePositions (i : InvestmentsAfterTransfer) := (i.positions.map countedInvestment).sum
def investmentCompany351 (i : InvestmentsAfterTransfer) :=
  i.diversifiesAfterPlansAndPortfolioExceptions && (i.ricOrReit || 5*eligiblePositions i > 4*totalPositions i)
def twoPositions (invested : Nat) : InvestmentsAfterTransfer :=
  ⟨false,true,[{kind := .stockDebtOrDerivative,value := invested,heldForInvestment := true},
   {kind := .preciousMetal,value := 100-invested,heldForInvestment := true,metalInActiveTrade := true}]⟩
theorem investment_tests :
    ¬investmentCompany351 (twoPositions 80) ∧ investmentCompany351 (twoPositions 81) ∧
    ¬investmentCompany351 {twoPositions 100 with diversifiesAfterPlansAndPortfolioExceptions := false} :=
  by decide +kernel

structure ControlSnapshot where
  combinedVotesBP : Nat
  countsByNonvotingClassBP : List Nat
  deriving Repr, FromJson, ToJson
inductive ContributionKind where
  | property | services | transfereeDebtWithoutSecurity | transfereeInterestSinceAcquisition
  deriving Repr, FromJson, ToJson, DecidableEq

-- A single priced property or a separately priced slice, including
-- any portion used to discharge debt under a court-supervised plan.
-- A qualifying corporate redistribution requires pre-distribution
-- ownership, with the specified further transactions disregarded.
structure CorporateFormation where
  kind : ContributionKind
  postExchange : ControlSnapshot
  ignoringCorporateDistribution : Option ControlSnapshot := none
  qualifying355IgnoringDispositionsAndIssues : Option ControlSnapshot := none
  issuerInvestments : InvestmentsAfterTransfer
  bankruptcyPlanStockToDischargeDebt : Bool := false
  ordinaryValue : Nat
  preference : Option (PreferenceIssue × Nat) := none
  cash : Nat
  additionalProperty : Option Payout.Assets := none
  obligations : Reorg.Assumed
  value : Nat
  transferorBasis : Nat
  planOfReorganization : Bool := false
  hasGift : Bool := false
  hasCompensation : Bool := false
  relatedAcquisition304 : Bool := false
  valuationControlPortfolioAndOtherStatutesConfirmed : Bool
  deriving Repr, FromJson, ToJson
def controlAtIssue (x : CorporateFormation) :=
  x.qualifying355IgnoringDispositionsAndIssues.getD (x.ignoringCorporateDistribution.getD x.postExchange)
def extraAsset (x : CorporateFormation) := (x.additionalProperty.map (·.distributedFMV)).getD 0
def contributors351 (x : CorporateFormation) : Reorg.Incorporator :=
  let c := controlAtIssue x
  ⟨c.combinedVotesBP,c.countsByNonvotingClassBP,x.kind == .property,
    investmentCompany351 x.issuerInvestments || x.bankruptcyPlanStockToDischargeDebt,
    x.ordinaryValue,x.preference.map (fun (p,v) => (terms351 p,v)),x.cash+extraAsset x⟩
def verifiedFormation (x : CorporateFormation) :=
  let k := contributors351 x
  let holdings := x.issuerInvestments
  x.valuationControlPortfolioAndOtherStatutesConfirmed && !x.relatedAcquisition304 &&
    k.allTransferorsVoteAfter ≤ 10000 && k.shareFractionEachOtherClass.all (· ≤ 10000) &&
    (!x.qualifying355IgnoringDispositionsAndIssues.isSome || x.ignoringCorporateDistribution.isSome) &&
    holdings.positions.all (fun p => p.attributedByRegulation ≤ p.value) &&
    (!holdings.diversifiesAfterPlansAndPortfolioExceptions || holdings.ricOrReit || totalPositions holdings > 0) &&
    x.preference.all (fun p => admissibleTerms p.1) &&
    x.additionalProperty.all (fun a =>
      a.cash+a.corporateNoteFMV+a.ownPrincipalOrOIDPrice+a.liabilityOnOtherProperty+a.otherLiabilityAssumed == 0) &&
    x.obligations.otherPayerAgreedAndExpected ≤ x.obligations.nonrecourse &&
    x.obligations.deductibleThatCreatedBasis ≤ x.obligations.paymentDeductibleOr736a &&
    x.obligations.paymentDeductibleOr736a ≤ Reorg.liability x.obligations &&
    x.value > 0 && Reorg.goodStock k + Reorg.boot k + Reorg.liability x.obligations == x.value
def debtRecognition351 (x : CorporateFormation) :=
  Reorg.excessDebt x.obligations x.transferorBasis
def bootGain351 (x : CorporateFormation) :=
  min (x.value-x.transferorBasis) (Reorg.boot (contributors351 x)+(debtRecognition351 x).1)
def issueGain (x : CorporateFormation) :=
  if verifiedFormation x && Reorg.reaches (contributors351 x) then
    some (bootGain351 x+(debtRecognition351 x).2)
  else none
theorem total_recognition_ceiling (x : CorporateFormation)
    (priced : Reorg.goodStock (contributors351 x) + Reorg.boot (contributors351 x) +
      Reorg.liability x.obligations = x.value) :
    bootGain351 x + (debtRecognition351 x).2 ≤ x.value-x.transferorBasis := by
  simp only [bootGain351,debtRecognition351,Reorg.excessDebt]
  split <;> simp only <;> omega
def newShares : CorporateFormation :=
  {kind := .property,postExchange := ⟨8000,[8000]⟩,issuerInvestments := ⟨false,false,[]⟩,
   ordinaryValue := 155000,preference := some (initialPreference,12500),cash := 7500,
   obligations := ⟨75000,0,0,0,0,0,false⟩,value := 250000,transferorBasis := 50000,
   valuationControlPortfolioAndOtherStatutesConfirmed := true}
theorem one_issuer_multiple_classes :
    issueGain newShares = some 45000 ∧
    issueGain {newShares with postExchange := ⟨8000,[7999]⟩} = none ∧
    issueGain {newShares with postExchange := ⟨6000,[7999]⟩,ignoringCorporateDistribution := some ⟨8000,[8000]⟩}
      = some 45000 ∧
    issueGain {newShares with ordinaryValue := 0,preference := some (initialPreference,167500)} = none :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
