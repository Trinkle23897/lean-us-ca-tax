import TaxLaw.MarketEntries
import TaxLaw.PlanTradeExceptions

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open EmployeePlan (Conduct Conflict)
inductive ProtectedPlan where
  | qualifiedTrust | ira | iraAnnuity | archer | hsa | coverdell | priorFinding
  | trust501c22 | government | churchWithoutElection | other
  deriving Repr, BEq, ToJson, FromJson
inductive OwnerParty where
  | ownerEmployee | iraBeneficiary | iraSponsor | shareholderEmployee (ownedBP : Nat)
  deriving Repr, ToJson, FromJson
inductive InsiderLink where
  | provider | employer | organization | corporateCapital | partnershipCapital | beneficialInterest
  | family | officerDirector | venture | control | paidAdvice | planDiscretion | delegated
  deriving Repr, ToJson, FromJson, BEq

structure PlanTrade where
  transaction : Conflict
  plan : ProtectedPlan := .qualifiedTrust
  noLookthroughPolicy : Bool := false
  noLookthroughFund : Bool := false
  relatedPlanDisqualification4223 : Bool := false
  insiderLinks : List InsiderLink := []
  disqualifiedOwnsEntity : Bool := false
  multipleLiable : Bool := false
  ownerRestrictions : Option OwnerParty := none
  shareholderEmployerStockSaleToESOP : Bool := false
  policyExemptionGranted : Bool := false
  individualAccountStatutoryDisqualification : Bool := false
  erisa408h : Bool := false
  qualifyingESOP : Bool := false
  sDistributionRepaysAcquisitionLoanWithReplacementIfRequired : Bool := false
  transferWithDebtAssumedOrLienWithinTenYears : Bool := false
  proposedRelief : List TradeRelief := []
  deriving Repr, ToJson, FromJson

def planTaxable4975 (x : PlanTrade) :=
  !x.noLookthroughPolicy && !x.noLookthroughFund &&
    !(x.plan == .other || x.plan == .government || x.plan == .churchWithoutElection)

def initialTrade (x : PlanTrade) : Conflict :=
  {x.transaction with
    conduct := if x.transferWithDebtAssumedOrLienWithinTenYears then .property else x.transaction.conduct
    employeeOrganizationEmployerOrProvider := x.transaction.employeeOrganizationEmployerOrProvider ||
      (x.plan == .trust501c22 && x.relatedPlanDisqualification4223)}

def subjectOwner : OwnerParty → Bool
  | .shareholderEmployee n => n > 500
  | _ => true

def excludesRelief4975 (x : PlanTrade) :=
  x.ownerRestrictions.any fun p =>
    let loanOnly := match p with | .iraBeneficiary | .iraSponsor => true | _ => false
    let esop := match p with
      | .shareholderEmployee _ => x.qualifyingESOP && x.shareholderEmployerStockSaleToESOP
      | _ => false
    let kind := (initialTrade x).conduct
    subjectOwner p &&
      ((kind == .loan && loanOnly) || kind == .service || (kind == .property && !esop))

def transactionReliefs (x : PlanTrade) :=
  x.proposedRelief.map (relief4975 (initialTrade x) (excludesRelief4975 x))

def exemptAccountOwner (x : PlanTrade) :=
  x.individualAccountStatutoryDisqualification &&
    [ProtectedPlan.ira,.archer,.hsa,.coverdell].contains x.plan

def tradeAfterRelief (x : PlanTrade) : Conflict :=
  let c := initialTrade x
  {c with
    transactionExempt := !planTaxable4975 x || c.transactionExempt || x.policyExemptionGranted ||
      x.erisa408h || (transactionReliefs x).any Prod.snd
    participantOwnerOrBeneficiaryOfDisqualifiedIRA :=
      exemptAccountOwner x || c.participantOwnerOrBeneficiaryOfDisqualifiedIRA}

structure PlanTradeCharge where
  prohibited : Bool
  firstCents : Nat
  secondCents : Nat
  creditOrRefundIfCollected : Bool
  closedByYearEnd : Option California.Date
  deriving Repr, DecidableEq, ToJson

def reviewPlanTrade (x : PlanTrade) : Option PlanTradeCharge := do
  let c := tradeAfterRelief x
  guard (c.day.valid && c.maximumGivenOrReceivedAtStart ≤ c.maximumGivenOrReceivedAtPeak &&
    [c.deficiencyMailed,c.taxAssessed,c.reversedAndMadeWhole].all
      (fun d => d.all (fun v => v.valid && v.stamp ≥ c.day.stamp)))
  let (first,second) := EmployeePlan.due4975 c
  return ⟨EmployeePlan.proscribed c,first,second,
    (transactionReliefs x).any (fun r => r.2 && r.1.contains 237),EmployeePlan.periodEnd c⟩

def reliefClaims4975 (x : PlanTrade) (start size : Nat) : TradeRows :=
  let hits := transactionReliefs x
  (List.range' start size).map fun i =>
    [clause (hits.any (fun r => r.1.contains i)) (!(hits.any (fun r => r.1.contains i && r.2)))
      (TradeEffect.applies "Satisfies this statutory relief route")]

def barredDealingRows (x : PlanTrade) : TradeRows :=
  let c := tradeAfterRelief x
  let p := x.plan
  let bill := reviewPlanTrade x
  let valid := bill.isSome
  let a := bill.getD ⟨false,0,0,false,none⟩
  let kind (v : Conduct) := traceIf (a.prohibited && c.conduct == v) "Prohibited dealing"
  let exempt (v : ProtectedPlan) := valueIf (p == v && exemptAccountOwner x) 0
  let plan (v : ProtectedPlan) := traceIf (p == v && planTaxable4975 x) "Covered plan"
  let link (v : InsiderLink) := traceIf (EmployeePlan.disqualified c && x.insiderLinks.contains v) "Disqualified person"
  let ownership (inverse : Bool) := c.employerOrRelatedControlBP ≥ 5000 && inverse == x.disqualifiedOwnsEntity
  let controlled (inverse : Bool) := ratioIf (ownership inverse) c.employerOrRelatedControlBP 10000
  let stake (inverse : Bool) (v : InsiderLink) :=
    ratioIf (ownership inverse && x.insiderLinks.contains v) c.employerOrRelatedControlBP 10000
  let endDate := a.closedByYearEnd
  let date (d : Option California.Date) := dateIf (d.isSome && d == endDate) (d.getD c.day)
  let amounts := c.serviceExcessInstead.getD (c.maximumGivenOrReceivedAtStart,c.maximumGivenOrReceivedAtPeak)
  let owner := excludesRelief4975 x
  let blocked (v : Conduct) := traceIf (owner && c.conduct == v) "Owner-employee limitation"
  let party := x.ownerRestrictions.map (fun t => match t with
    | .shareholderEmployee _ => 161 | .iraBeneficiary => 162 | .iraSponsor => 163 | .ownerEmployee => 0)
  let byType (n : Nat) := traceIf (party == some n && x.ownerRestrictions.any subjectOwner) "Owner-equivalent party"

  [[ratioIf valid a.firstCents 100, checkIf (!valid) "Confirm dates and valuations"],
   [ratioIf valid a.secondCents 100],
   [traceIf a.prohibited "Prohibited transaction"],
   [kind .property],
   [kind .loan],
   [kind .service],
   [kind .planAssetUse],
   [kind .selfDeal],
   [kind .personalConsideration]] ++
  List.replicate 5 [traceIf x.policyExemptionGranted "Exemption granted after findings and notice"] ++
  [[exempt .ira],
   [exempt .archer],
   [exempt .coverdell],
   [exempt .hsa],
   [valueIf x.erisa408h 0],
   [traceIf ((transactionReliefs x).any Prod.snd) "Statutory exception"]] ++
  reliefClaims4975 x 20 81 ++

  [[traceIf (planTaxable4975 x) "Plan covered"],
   [plan .qualifiedTrust],
   [plan .ira],
   [plan .iraAnnuity],
   [plan .archer],
   [plan .hsa],
   [plan .coverdell],
   [plan .priorFinding],
   [traceIf (EmployeePlan.disqualified c) "Disqualified"],
   [traceIf c.fiduciary "Fiduciary"],
   [link .provider],
   [link .employer],
   [link .organization],
   [controlled false],
   [stake false .corporateCapital],
   [stake false .partnershipCapital],
   [stake false .beneficialInterest],
   [controlled false],
   [link .family],
   [controlled true],
   [stake true .corporateCapital],
   [stake true .partnershipCapital],
   [stake true .beneficialInterest],
   [controlled true],
   [link .officerDirector, ratioIf (c.relatedShareWageOrVentureBP ≥ 1000) c.relatedShareWageOrVentureBP 10000],
   [link .venture],
   [checkIf true "Check regulations for reduced percentage"],
   [traceIf c.fiduciary "Fiduciary"],
   [link .control],
   [link .paidAdvice],
   [link .planDiscretion],
   [link .delegated],
   [checkIf (x.insiderLinks.contains .corporateCapital) "267(c) attribution with plan family"],
   [checkIf (x.insiderLinks.contains .partnershipCapital || x.insiderLinks.contains .beneficialInterest) "Modified noncorporate attribution"],
   [link .family]] ++
  List.replicate 4 [traceIf x.qualifyingESOP "Qualified ESOP"] ++
  [[checkIf x.qualifyingESOP "Section 409(l) employer securities"],
   [plan .trust501c22],
   [plan .trust501c22],
   [traceIf (p == .trust501c22 && x.relatedPlanDisqualification4223) "Receiving plan insider"],
   [traceIf a.prohibited "Taxable period and liability"],
   [traceIf (a.prohibited && x.multipleLiable) "Joint and several"],
   [dateIf a.prohibited c.day, date endDate],
   [date c.deficiencyMailed],
   [date c.taxAssessed],
   [date c.reversedAndMadeWhole],
   [traceIf x.transferWithDebtAssumedOrLienWithinTenYears "Treated as sale or exchange"],
   [valueIf a.prohibited amounts.1, valueIf a.prohibited amounts.2],
   [valueIf a.prohibited amounts.1],
   [valueIf (a.secondCents > 0) amounts.2],
   [dateIf c.reversedAndMadeWhole.isSome (c.reversedAndMadeWhole.getD c.day)],
   [traceIf owner "Only (d)(9) and (d)(12) remain among ordinary exceptions"],
   [blocked .loan],
   [blocked .service],
   [blocked .property],
   [traceIf owner "Only (d)(9) and (d)(12) remain among ordinary exceptions"],
   [traceIf (x.ownerRestrictions.any subjectOwner) "Owner employee or statutory equivalent"],
   [byType 161],
   [byType 162],
   [byType 163],
   [traceIf (x.qualifyingESOP && x.shareholderEmployerStockSaleToESOP) "Property exception to owner bar"],
   [blocked .loan],
   [byType 161],
   [traceIf (x.qualifyingESOP && x.sDistributionRepaysAcquisitionLoanWithReplacementIfRequired) "No violation merely from qualifying loan repayment"]] ++
  reliefClaims4975 x 168 67 ++
  [[traceIf (x.proposedRelief.any (fun r => match r with | .corrected t => t.sponsorAndEmployerAsset | _ => false))
        "Sponsor or affiliate with employer asset blocks correction route"],
   [traceIf (x.proposedRelief.any (fun r => match r with | .corrected t => t.knowledgeAtEntry | _ => false))
        "Knowledge blocks correction route"],
   [traceIf a.creditOrRefundIfCollected "No assessment, abate and credit or refund if paid"]] ++
  reliefClaims4975 x 238 40 ++

  [[traceIf (!planTaxable4975 x) "Outside coverage"],
   [valueIf x.noLookthroughPolicy 0],
   [valueIf (p == .government) 0],
   [valueIf (p == .churchWithoutElection) 0],
   [valueIf x.noLookthroughFund 0],
   [checkIf (a.firstCents > 0 || a.secondCents > 0) "Notify Labor and allow opportunity for correction or comment"],
   [checkIf a.prohibited "ERISA coordination"]]


def blockPlan (bps : Nat) : PlanTrade :=
  {transaction := ⟨.property,false,true,false,0,0,false,false,false,30000,32000,none,
      ⟨2024,12,31⟩,some ⟨2025,4,3⟩,none,none⟩,
   proposedRelief := [.block 10000 300000 2 bps true true], insiderLinks := [.provider]}

theorem block_share_aggregates_sponsor :
    (reviewPlanTrade (blockPlan 1000)).map PlanTradeCharge.firstCents = some 0 ∧
    (reviewPlanTrade (blockPlan 1001)).map PlanTradeCharge.firstCents = some 450000 ∧
    (reviewPlanTrade (blockPlan 1001)).map PlanTradeCharge.secondCents = some 3200000 := by decide +kernel

def planDealingCalcRule (k : String) (x : PlanTrade) : Option (Resolution PlanTradeCharge) := do
  guard (["US:4975"].contains k)
  let r ← reviewPlanTrade x
  return .onlyWhen true r r

theorem planDealingCalc_exact (k : String) (x : PlanTrade) (r : PlanTradeCharge) :
    resolve (planDealingCalcRule k) x = some r ↔ permits (planDealingCalcRule k) x r :=
  prescribed_effect _ _ _

inductive PlanDealingIssue where
  | barredDealing (facts : PlanTrade)
  deriving Repr, ToJson, FromJson

def planDealingPlan : PlanDealingIssue → Plan TradeEffect
  | .barredDealing x => ⟨"US:4975",barredDealingRows x⟩

abbrev planDealingRule := readPlan planDealingPlan
theorem planDealing_cases (k : String) (x : PlanDealingIssue) (v : Judgments TradeEffect) :
    resolve (planDealingRule k) x = some v ↔ permits (planDealingRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
