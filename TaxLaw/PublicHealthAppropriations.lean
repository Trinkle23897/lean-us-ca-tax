import TaxLaw.MarketEntries
import TaxLaw.FederalTrustReceipts

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive DisabilityUse where
  | defaultBenefit | pre1970 | laborExpense | generalRepay | laborAdmin | treasuryAdmin | refundOperator | reversedDisallowance
  deriving Repr, DecidableEq, ToJson, FromJson
structure CoalDisability where
  taxes : Nat
  repayments : Nat
  penalties : Nat
  exemptTrust : Nat
  advanceRequested : Nat
  outstandingPlusInterest : Nat
  authorizedEarmarkedClaim : Nat
  daysAfterDetermination : Nat
  daysPastPayment : Nat
  availableToRepay : Bool
  operatorLiable : Bool
  paymentNeverBegan : Bool
  paymentUnmade : Bool
  accrualAfterInitialDetermination : Bool
  pre1981ActClaim : Bool
  lastJobBefore1970 : Bool
  paidBeforeApril1978 : Bool
  periodFrom1974 : Bool
  postFebruary1978 : Bool
  denialPreMarch1978ThenApproved : Bool
  use : DisabilityUse
  deriving Repr, ToJson, FromJson

structure CompensationFund where
  excise4131 : Nat
  chapterOneDecrease : Nat
  refund4132Or6416 : Nat
  estimatedRefund : Nat
  currentAdmin : Nat
  usedAdmin : Nat
  finalClaim : Nat
  availableAfterEarlierClaims : Nat
  administered : California.Date
  impermissibleExpenditure : Bool
  taxableAtPayment : Bool
  authorizedAward : Bool
  deriving Repr, ToJson, FromJson

structure OutcomesFund where
  year : Nat
  grossFees : Nat
  chapterOneDecrease : Nat
  transfer1183 : Nat
  unusedAfterSunset : Nat
  impermissibleExpenditure : Bool
  deriving Repr, ToJson, FromJson

structure TrustAssets where
  balance : Nat
  currentNeeds : Nat
  initialPrice : Nat
  marketPrice : Nat
  interestAndSaleProceeds : Nat
  interestBearingUSIssue : Bool
  originalAcquisition : Bool
  sale : Bool
  deriving Repr, ToJson, FromJson

def disabilityPaid (x : CoalDisability) : Nat :=
  let qualified : Bool := match x.use with
  | .defaultBenefit => !x.operatorLiable ||
      (((x.paymentNeverBegan && x.daysAfterDetermination > 30) ||
        (x.paymentUnmade && x.daysPastPayment > 30)) &&
        (x.pre1981ActClaim || x.accrualAfterInitialDetermination))
  | .pre1970 => x.lastJobBefore1970
  | .laborExpense => x.paidBeforeApril1978 && x.periodFrom1974
  | .generalRepay => x.availableToRepay
  | .laborAdmin | .treasuryAdmin => x.postFebruary1978
  | .refundOperator => x.paidBeforeApril1978 && x.lastJobBefore1970
  | .reversedDisallowance => x.denialPreMarch1978ThenApproved
  if qualified then x.authorizedEarmarkedClaim else 0

def vaccineAwardAvailable (x : CompensationFund) :=
  x.authorizedAward && x.taxableAtPayment && x.administered.stamp > 19880930 &&
    x.finalClaim ≤ x.availableAfterEarlierClaims

def outcomesResources (x : OutcomesFund) :=
  (AgencyFunds.researchRevenue x.year (x.grossFees-x.chapterOneDecrease) x.transfer1183
    x.impermissibleExpenditure).getD 0
def outcomesHHS (x : OutcomesFund) := if x.year ≥ 2011 then outcomesResources x/5 else 0

inductive TreasuryHealthFund where
  | lung (credits advance repay allowableClaim : Nat)
  | compensation (netReceipts currentRefund : Nat) (adjustment : Int) (allowedAdmin awardPayable : Nat)
  | research (gross institute agency secretary treasury : Nat)
  | assets (investable : Nat) (acquisition : Option Nat) (disposal : Option Nat) (credit : Nat)
  deriving Repr, DecidableEq, ToJson

def disabilityTrustValue (x : CoalDisability) : TreasuryHealthFund :=
  .lung (x.taxes+x.repayments+x.penalties+x.exemptTrust) x.advanceRequested
    (if x.availableToRepay then x.outstandingPlusInterest else 0) (disabilityPaid x)

def injuryTrustValue (x : CompensationFund) : TreasuryHealthFund :=
  .compensation (if x.impermissibleExpenditure then 0 else x.excise4131-x.chapterOneDecrease)
    x.refund4132Or6416 (AgencyFunds.trueUp x.estimatedRefund x.refund4132Or6416)
    (min x.currentAdmin (9500000-x.usedAdmin)) (if vaccineAwardAvailable x then x.finalClaim else 0)

def outcomesTrustValue (x : OutcomesFund) : TreasuryHealthFund :=
  let a := outcomesResources x
  let h := outcomesHHS x
  .research a (a-h) (4*h/5) (h-4*h/5) (if x.year > 2029 then x.unusedAfterSunset else 0)

def investTrustValue (x : TrustAssets) : TreasuryHealthFund :=
  .assets (x.balance-x.currentNeeds)
    (if x.interestBearingUSIssue && !x.sale then some (if x.originalAcquisition then x.initialPrice else x.marketPrice) else none)
    (if x.sale then some x.marketPrice else none) x.interestAndSaleProceeds


theorem outcomes_last_annual_transfer :
    outcomesTrustValue ⟨2029,0,0,0,0,false⟩ = .research 399000000 319200000 63840000 15960000 0 ∧
    outcomesTrustValue ⟨2030,0,0,0,750,false⟩ = .research 0 0 0 0 750 := by
  decide +kernel
def disabilityTrustRows (x : CoalDisability) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let payFor (a : DisabilityUse) := val (a == x.use) (disabilityPaid x)

  [[traceIf true "Treasury, Labor and HHS trustees"],
   [traceIf true "Treasury, Labor and HHS trustees"],
   [val true x.taxes],
   [val true (x.repayments+x.penalties+x.exemptTrust)],
   [val true x.repayments],
   [val true x.penalties],
   [val true x.exemptTrust],
   [val true x.advanceRequested],
   [val x.availableToRepay x.outstandingPlusInterest],
   [val x.availableToRepay x.outstandingPlusInterest],
   [val true (disabilityPaid x)],
   [payFor .defaultBenefit],
   [ok x.operatorLiable],
   [ok (x.operatorLiable && x.paymentNeverBegan && x.daysAfterDetermination > 30)],
   [ok (x.operatorLiable && x.paymentUnmade && x.daysPastPayment > 30)],
   [ok (!x.pre1981ActClaim && x.accrualAfterInitialDetermination)],
   [ok (!x.operatorLiable)],
   [payFor .pre1970],
   [payFor .laborExpense],
   [payFor .generalRepay],
   [ok x.postFebruary1978],
   [payFor .laborAdmin],
   [payFor .treasuryAdmin],
   [payFor .refundOperator],
   [payFor .reversedDisallowance],
   [checkIf true "Fixed references to Black Lung Benefits Act"]]

def injuryTrustRows (x : CompensationFund) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  List.flatten
    [List.replicate 3 [val (!x.impermissibleExpenditure) (x.excise4131-x.chapterOneDecrease)],
     [[val true x.excise4131],
      [val true x.chapterOneDecrease]],
     List.replicate 3 [val x.impermissibleExpenditure 0],
     [[val (vaccineAwardAvailable x) x.finalClaim],
      [val (vaccineAwardAvailable x) x.finalClaim],
      [dateIf (x.administered.stamp > 19880930) x.administered],
      [ok x.taxableAtPayment],
      [val true (min x.currentAdmin (9500000-x.usedAdmin))],
      [val true x.refund4132Or6416],
      [valueIf true (AgencyFunds.trueUp x.estimatedRefund x.refund4132Or6416)]],
     List.replicate 3 [traceIf x.authorizedAward "Trust-only claims in order of final determination"]]

def outcomesTrustRows (x : OutcomesFund) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n
  let yr := x.year
  let total := outcomesResources x
  let net := x.grossFees-x.chapterOneDecrease
  let base := (AgencyFunds.yearly yr 0).getD 0
  let h := outcomesHHS x

  List.flatten
    [[[val true total],
      [val true total],
      [val (yr == 2010) base],
      [val (yr == 2011) base],
      [val (yr == 2012) base],
      [val (yr == 2013) base],
      [val (yr == 2013) net],
      [val (yr == 2013) base],
      [val (yr ≥ 2014 && yr < 2020) base],
      [val (yr ≥ 2014 && yr < 2020) net],
      [val (yr ≥ 2014 && yr < 2020) base],
      [val (yr ≥ 2020 && yr ≤ 2029) base],
      [val (yr ≥ 2020 && yr ≤ 2029) net],
      [val (yr ≥ 2020 && yr ≤ 2029) base],
      [val true base],
      [val true x.transfer1183]],
     List.replicate 3 [val x.impermissibleExpenditure 0],
     [[val (yr ≥ 2020 && yr ≤ 2029) base],
      [val (yr == 2020) base],
      [val (yr == 2021) base],
      [val (yr == 2022) base],
      [val (yr == 2023) base],
      [val (yr == 2024) base],
      [val (yr == 2025) base],
      [val (yr == 2026) base],
      [val (yr == 2027) base],
      [val (yr == 2028) base],
      [val (yr == 2029) base],
      [traceIf true "Treasury trustee"],
      [val true (total-h)]],
     List.replicate 3 [val true h],
     [[val true (4*h/5)],
      [val true (h-4*h/5)],
      [val true net],
      [val true x.grossFees],
      [val true x.chapterOneDecrease],
      [val (yr > 2029) x.unusedAfterSunset]]]

def investTrustRows (x : TrustAssets) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n

  [[countIf true 5],
   [val true (x.balance-x.currentNeeds)],
   [val (x.interestBearingUSIssue && !x.sale && x.originalAcquisition) x.initialPrice],
   [val (x.interestBearingUSIssue && !x.sale && !x.originalAcquisition) x.marketPrice],
   [val x.sale x.marketPrice],
   [val true x.interestAndSaleProceeds]]

inductive TrustAppropriationsQuestion where
  | disabilityTrust (facts : CoalDisability)
  | injuryTrust (facts : CompensationFund)
  | outcomesTrust (facts : OutcomesFund)
  | investTrust (facts : TrustAssets)
  deriving Repr, ToJson, FromJson

def trustAppropriationsPlan : TrustAppropriationsQuestion → Plan TradeEffect
  | .disabilityTrust x => ⟨"US:9501",disabilityTrustRows x⟩
  | .injuryTrust x => ⟨"US:9510",injuryTrustRows x⟩
  | .outcomesTrust x => ⟨"US:9511",outcomesTrustRows x⟩
  | .investTrust x => ⟨"US:9602",investTrustRows x⟩

abbrev trustAppropriationsRule := readPlan trustAppropriationsPlan
theorem trustAppropriations_cases (k : String) (x : TrustAppropriationsQuestion) (v : Judgments TradeEffect) :
    resolve (trustAppropriationsRule k) x = some v ↔ permits (trustAppropriationsRule k) x v :=
  prescribed_effect _ _ _

def trustAppropriationsAnswer (x : TrustAppropriationsQuestion) :=
  some (match x with
    | .disabilityTrust q => disabilityTrustValue q
    | .injuryTrust q => injuryTrustValue q
    | .outcomesTrust q => outcomesTrustValue q
    | .investTrust q => investTrustValue q)

def trustAppropriationsCalcRule (k : String) (x : TrustAppropriationsQuestion) : Option (Resolution TreasuryHealthFund) := do
  let ok : Bool := match x with
    | .disabilityTrust _ => k == "US:9501"
    | .injuryTrust _ => k == "US:9510"
    | .outcomesTrust _ => k == "US:9511"
    | .investTrust _ => k == "US:9602"
  guard ok
  let r ← trustAppropriationsAnswer x
  return .onlyWhen true r r

theorem trustAppropriationsCalc_exact (k : String) (x : TrustAppropriationsQuestion) (r : TreasuryHealthFund) :
    resolve (trustAppropriationsCalcRule k) x = some r ↔ permits (trustAppropriationsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
