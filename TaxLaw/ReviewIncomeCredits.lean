import TaxLaw.ReviewEvidence
import TaxLaw.HistoricalHealthClaim
import TaxLaw.ReportingUseAndCommunityIncome

namespace TaxLaw.HistoricalCreditEvidence
open Lean CodeConstructionLaw ReviewEvidence
open BusinessCreditsLaw (CoverageYear coverageKnown qualifyingMonths fullHctc)

/-- One 2021 Form 8885 with Form 8962 and the ordinary Table 5 limit.
    Months and other premium allocations have already been established.
    Amounts use whole dollars throughout both worksheets. -/
structure Reconciliation where
  coverage : CoverageYear
  sameBeneficiaryOtherMarketplaceMonth : Bool
  singleStatus : Bool
  percentFPL8962Line5 : Nat
  ordinaryTable5AndOne8885 : Bool
  deriving Repr, ToJson, FromJson

def limit (x : Reconciliation) : Option Nat :=
  let y := x.coverage
  let f := x.percentFPL8962Line5
  if y.advances7527 == 0 || !x.sameBeneficiaryOtherMarketplaceMonth ||
      y.independent36BForOtherMonths == 0 || f ≥ 400 then none
  else some ((if f < 200 then 325 else if f < 300 then 800 else 1350) *
    if x.singleStatus then 1 else 2)

structure Balance where
  repayPTC : Nat
  repayHCTC : Nat
  netPTCCredit : Nat
  netHCTCCredit : Nat
  deriving DecidableEq, Repr

def worksheets (advanceP allowedP advanceH allowedH : Nat) (cap : Option Nat) : Balance :=
  let extraP := advanceP - allowedP
  let extraH := advanceH - allowedH
  let creditP := allowedP - advanceP
  let creditH := allowedH - advanceH
  let p := min extraP ((cap.map (· + creditH)).getD extraP)
  let h := min extraH ((cap.map (fun n => n + creditP - p)).getD extraH)
  ⟨p,h,creditP,creditH⟩

def increase (b : Balance) := b.repayPTC + b.repayHCTC - (b.netPTCCredit + b.netHCTCCredit)

/-- Cross-credit reductions on the two forms implement the substituted
    combined excess for every combination of advances and allowed credits. -/
theorem substitution (a p b h : Nat) (cap : Option Nat) :
    increase (worksheets a p b h cap) =
      min (a+b-(p+h)) (cap.getD (a+b)) := by
  cases cap <;> simp only [increase, worksheets, Option.map, Option.getD] <;> omega

def result (x : Reconciliation) :=
  let y := x.coverage
  worksheets y.acaAdvances y.independent36BForOtherMonths y.advances7527 (fullHctc y) (limit x)

def health (x : Reconciliation) : List (Norm Effect) :=
  let y := x.coverage
  let active := y.year == 2021 && coverageKnown y &&
    (y.advances7527 > 0 || !(qualifyingMonths y).isEmpty)
  let ok := active && x.ordinaryTable5AndOne8885
  let b := result x
  [clause (!active || !x.ordinaryTable5AndOne8885) False
     (.missing "Establish 2021 coordination, one Form 8885 and the ordinary limitation rules."),
   clause ok (limit x).isNone (.units "base repayment limit in dollars" ((limit x).getD 0)),
   clause ok False (.units "8962 repayment in dollars" b.repayPTC),
   clause ok False (.units "excess advance HCTC repayment in dollars" b.repayHCTC),
   clause ok False (.units "remaining PTC in dollars" b.netPTCCredit),
   clause ok False (.units "remaining HCTC in dollars" b.netHCTCCredit),
   clause ok False (.units "positive net increase in dollars" (increase b))]

def jointCredit : Reconciliation := ⟨BusinessCreditsLaw.tradeFamily 2021,true,true,199,true⟩

theorem health_limits :
    result jointCredit = ⟨500,0,0,325⟩ ∧
    increase (result jointCredit) = 175 ∧
    limit {jointCredit with percentFPL8962Line5 := 400} = none ∧
    worksheets 0 200 900 200 (some 325) = ⟨0,525,200,0⟩ := by decide +kernel

/-- Rev. Proc. 2013-34 §4.01(3)–(7). The attributable amount
    accounts for any established exception under (7). -/
structure Spouse where
  omitted : IncomeDeductionsLaw.OmittedShare
  timelyForRequestedPortion : Bool
  fraudulentAssetSchemeOrKnowingFraudulentReturn : Bool
  coveredAttributableDollars : Nat
  disqualifiedAssetValue : Nat
  assetExceptionEstablished : Bool
  deriving Repr, ToJson, FromJson

def ceiling (x : Spouse) :=
  let available := x.omitted.liabilityOnShare -
    (if x.assetExceptionEstablished then 0 else x.disqualifiedAssetValue)
  min available x.coveredAttributableDollars

def equitable (x : Spouse) : List (Norm Effect) :=
  let q := x.omitted
  let shift := IncomeDeductionsLaw.omissionShift false q
  let may := (ReceiptsLaw.ifOmitted false q.tests).mayRelieve && x.timelyForRequestedPortion &&
    !x.fraudulentAssetSchemeOrKnowingFraudulentReturn && ceiling x > 0
  let invalid := x.coveredAttributableDollars > q.liabilityOnShare ||
    q.reliefGranted.any (fun g => g > ceiling x || (g > 0 && !may))
  let established := may && !invalid && q.reliefGranted.isSome
  let amount := q.reliefGranted.getD 0
  [clause shift False (.units "income in dollars allocated to the other spouse" q.amount),
   clause invalid False (.conflict "Grant or attributable amount exceeds the eligible liability."),
   clause may invalid (.units "ceiling on equitable relief in dollars" (ceiling x)),
   clause (may && !invalid && q.reliefGranted.isNone) False (.missing "IRS decision and amount. A denial is zero."),
   clause established False (.units "dollars relieved by IRS" amount),
   clause established False (.units "dollars of this liability remaining" (q.liabilityOnShare-amount : Nat))]

def spouse : Spouse :=
  ⟨{IncomeDeductionsLaw.omittedCommunityShare with reliefGranted := some 900},true,false,1000,300,false⟩

theorem partial_and_pending :
    ceiling spouse = 900 ∧
    ((equitable spouse).map judge)[5]? = some (.enacted (.units "dollars of this liability remaining" 300)) ∧
    ((equitable {spouse with omitted := IncomeDeductionsLaw.omittedCommunityShare}).map judge)[4]? = some .unmet ∧
    ((equitable {spouse with disqualifiedAssetValue := 301}).map judge)[4]? = some .unmet :=
  by decide +kernel

end TaxLaw.HistoricalCreditEvidence
