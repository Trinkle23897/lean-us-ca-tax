import TaxLaw.ShareQualification
import TaxLaw.CompanyAndInvestorAmounts

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def transferorRows351 (x : CorporateFormation) : List Finding :=
  let k := contributors351 x
  let ok := verifiedFormation x
  let eligible := ok && Reorg.reaches k
  let extra := Reorg.boot k+(debtRecognition351 x).1
  let mixed := eligible && extra > 0
  let excluded := ok && x.kind != .property
  [[clause eligible (extra > 0) (.dollars 0),
    clause (¬ok) False (.review "Verify property, both sides of the exchange, control and valuation."),
    clause (ok ∧ ¬eligible) False (.instruction "Determine the treatment under the applicable rules outside §351.")],
   amountIf mixed extra, amountIf mixed (bootGain351 x),
   amountIf mixed (x.cash+(debtRecognition351 x).1), amountIf mixed (extraAsset x+Reorg.badStock k),
   instructionIf mixed "No loss is recognized.",
   instructionIf (ok && x.ignoringCorporateDistribution.isSome) "Disregard the transferor corporation's stock distribution.",
   instructionIf (ok && x.qualifying355IgnoringDispositionsAndIssues.isSome)
     "Also disregard shareholder dispositions and further issues for the distributing corporation's transfer.",
   instructionIf excluded "Classify the consideration for the shares.",
   amountIf (ok && x.kind == .services) x.value,
   amountIf (ok && x.kind == .transfereeDebtWithoutSecurity) x.value,
   amountIf (ok && x.kind == .transfereeInterestSinceAcquisition) x.value,
   instructionIf excluded "The stock is issued for consideration other than property."]

def transfereeRows351 (x : CorporateFormation) : List Finding :=
  let k := contributors351 x
  let ok := verifiedFormation x
  let investment := ok && investmentCompany351 x.issuerInvestments
  let schedule := x.issuerInvestments.positions
  let count := fun t => amountIf ok (((schedule.filter (fun p => p.kind == t)).map countedInvestment).sum)
  let corporate := ok && Reorg.reaches k && !x.planOfReorganization
  [instructionIf (ok && k.investmentCompanyDiversificationOrBankruptcyException) "The statutory exception applies.",
   instructionIf investment "Diversification in a qualifying investment company.",
   count .stockDebtOrDerivative,amountIf ok (eligiblePositions x.issuerInvestments),
   count .money,count .stockDebtOrDerivative,count .currency,count .fundOrConvertibleInterest,
   count .preciousMetal,count .substantiallyAllListed,count .partlyListed,count .designated,
   amountIf ok (((schedule.filter (·.exemptByRegulation)).map (·.value)).sum),
   amountIf (ok && x.bankruptcyPlanStockToDischargeDebt) x.value,
   instructionIf corporate "Apply the distributing corporation rules.",
   instructionIf (ok && Reorg.reaches k) "There is full or partial nonrecognition for this transferor.",
   instructionIf corporate "Outside a reorganization plan.",
   amountIf corporate ((x.additionalProperty.map Payout.corporateGain).getD 0)]

def preferredRows351 (x : CorporateFormation) : List Finding :=
  let k := contributors351 x
  let issue := x.preference.map Prod.fst
  let valid := verifiedFormation x && issue.isSome
  let bad := valid && x.kind == .property && Reorg.badStock k > 0
  let good := Reorg.goodStock k
  let eligible := bad && Reorg.reaches k
  let feature := fun (test : PreferenceIssue → Bool) => instructionIf (valid && issue.any test)
  let terms := fun (test : PreferenceIssue → RepurchaseTerm → Bool) =>
    feature (fun i => i.repurchases.any (test i))
  let trigger := fun right => terms (fun i t => t.kind == right && countedRight i t && preferredIssue i)
  [amountIf bad (Reorg.badStock k),
   instructionIf bad "The stock-only rule is unavailable.",
   amountIf (bad && good > 0) good,amountIf eligible (bootGain351 x),amountIf eligible (Reorg.badStock k),
   instructionIf valid "Evaluate each repurchase provision separately.",
   feature badPreference "Nonqualified preferred stock.",
   trigger .holderPut "Holder can require purchase.",
   trigger .issuerObligation "Obligatory purchase.",
   trigger .issuerCall "Issuer or related party call more likely than not at issue.",
   feature (fun i => preferredIssue i && i.variableByRateCommodityOrIndex) "Dividend varies with an index.",
   terms (fun i t => firstTwenty i t && !t.remoteAtIssue) "Exercisable within the first twenty years and nonremote.",
   terms exceptedRight "Disregard this repurchase term.",
   terms (fun i t => t.deathDisabilityOrIncapacityOnly && !tradedIssuers i) "Death, disability or mental incapacity only.",
   terms (fun _ t => t.reasonableServiceCompensationAndSeparationOnly) "Reasonable service compensation and separation only.",
   feature tradedIssuers "Disable the death or incapacity exception.",
   feature (·.acquiredOrRelinquishedGroupTraded) "A relevant class is readily tradable.",
   feature (·.plannedGroupTrading) "A transaction or series will make the class readily tradable.",
   instructionIf valid "Apply the preferred stock and related-person definitions.",
   feature preferredIssue "Limited and preferred with no significant growth participation.",
   terms (fun _ t => t.issuerOrPersonRelated267bOr707b) "Issuer or a party related under §267(b) or §707(b).",
   instructionIf valid "Apply implementing regulations, including those for §§354–356."]

inductive FormationCase where
  | issue351 (x : CorporateFormation)
  deriving Repr, FromJson, ToJson
def controlledIssuePlan : FormationCase → Plan Effect
  | .issue351 x =>
    let eligible := (issueGain x).isSome
    ⟨"US:351",transferorRows351 x ++ transfereeRows351 x ++ preferredRows351 x ++ [
      [clause eligible False (.dollars (debtRecognition351 x).2),
       clause eligible False (.dollars ((issueGain x).getD 0))],
      instructionIf eligible "Determine stock basis under §358 and asset basis under §362.",
      instructionIf (eligible && x.hasGift) "Consider the gift under §2501 and following.",
      instructionIf (x.hasCompensation || x.kind == .services) "Include compensation under §61(a)(1).",
      instructionIf x.relatedAcquisition304 "Apply §304(b)(3) before finalizing the exchange."]⟩
abbrev foundersExchangeRule := readPlan controlledIssuePlan
theorem foundersExchange_cases (k : String) (q : FormationCase) (v : Judgments Effect) :
    resolve (foundersExchangeRule k) q = some v ↔ permits (foundersExchangeRule k) q v :=
  prescribed_effect _ _ _

-- A single appreciated domestic investment lot, transferred at fair
-- value by a taxable founder. The later sale is by the C corporation.
structure FounderAndCompany where
  formation : CorporateFormation
  stateAdjustedBasis : Nat
  jointElectionBothJurisdictions : Bool
  wages : Nat
  company : Corp.Corporation2025
  salePriceThisYear : Option Nat
  federalAndStateScopeConfirmed : Bool
  deriving Repr, FromJson, ToJson
def asCapitalInput (y : FounderAndCompany) : Reorg.CapitalInput :=
  let x := y.formation
  ⟨contributors351 x,x.obligations,x.transferorBasis,y.stateAdjustedBasis,x.value,y.jointElectionBothJurisdictions,
    y.wages,y.company,y.salePriceThisYear,y.federalAndStateScopeConfirmed⟩
def bothAfterIssue (y : FounderAndCompany) : Option Reorg.Two := do
  let x := y.formation
  guard (verifiedFormation x && !x.hasGift && !x.hasCompensation && !x.relatedAcquisition304 &&
    x.additionalProperty.isNone && !x.planOfReorganization && x.ignoringCorporateDistribution.isNone)
  (Reorg.exchange (asCapitalInput y)).toOption
structure TransferTaxes where
  moneyLike : Nat
  badPreferredBasis : Nat
  federal : Reorg.Consequence
  state : Reorg.Consequence
  company : CompanyTaxes
  owner : InvestorTaxes
  deriving DecidableEq, Repr, ToJson
def formationLines (r : Reorg.Two) : TransferTaxes :=
  ⟨r.moneyLike,r.badPreferredBasis,r.federal,r.state,companyTaxLines r.company,investorTaxLines r.owner⟩
def formationTaxRule (k : String) (q : FounderAndCompany) : Option (Resolution TransferTaxes) :=
  if ["US:351","US:357","US:358","US:362","17321","24451"].contains k then
    (bothAfterIssue q).map fun r => .onlyWhen true (formationLines r) (formationLines r) else none
theorem formationTax_cases (k : String) (q : FounderAndCompany) (v : TransferTaxes) :
    resolve (formationTaxRule k) q = some v ↔ permits (formationTaxRule k) q v :=
  prescribed_effect _ _ _
def twoAssetBases (control : Nat) : FounderAndCompany :=
  ⟨{newShares with postExchange := ⟨8000,[control]⟩},90000,false,120000,Cases.company,some 320000,true⟩
def gainBothStages (y : FounderAndCompany) :=
  (bothAfterIssue y).map fun r =>
    (r.federal.recognized,r.state.recognized,r.federal.saleGain,r.state.saleGain)
theorem two_stages_of_formation :
    gainBothStages (twoAssetBases 8000) = some (45000,20000,225000,210000) ∧
    gainBothStages (twoAssetBases 7999) = some (200000,160000,70000,70000) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
