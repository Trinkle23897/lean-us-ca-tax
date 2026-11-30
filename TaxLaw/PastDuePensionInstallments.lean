import TaxLaw.LimitsOnFundingAccounts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw California

structure FundingPaymentYear where
  firstMonth : Date
  previousShortfall : Bool
  currentBase : Nat
  priorTwelveMonthBeforeWaiver : Option Nat
  number : Nat
  appliedCentsAfterOlderDue : Nat
  appliedLiquidCents : Nat
  liquidity : QuarterFunding
  liquidIncreaseCapCents : Nat
  coveredBy4021 : Bool
  currentFundedBP : Nat
  missedPaymentOn : Option Date
  balanceWithInterest : Nat
  aggregateForLien : Nat
  ordinaryInterestBP : Nat
  federalMidTermBP : Nat
  deriving Repr, ToJson, FromJson

def quarterlyAnnualCents (x : FundingPaymentYear) :=
  let ordinary := 90*x.currentBase
  if !x.previousShortfall then 0 else
    min ordinary ((x.priorTwelveMonthBeforeWaiver.map (100*·)).getD ordinary)

def dueQuarterly (x : FundingPaymentYear) : Option Date :=
  if x.firstMonth.valid && x.firstMonth.day == 1 && 1 ≤ x.number && x.number ≤ 4 then
    some (ISO.afterMonths {x.firstMonth with day := 15} (3*x.number)) else none

def liquidArrears (x : FundingPaymentYear) : Option Nat := do
  if !x.previousShortfall then return 0
  guard (x.appliedLiquidCents ≤ x.appliedCentsAfterOlderDue)
  let cash ← shortage x.liquidity
  let regular := (quarterlyAnnualCents x+3)/4
  return min (100*cash) (regular+x.liquidIncreaseCapCents)-x.appliedLiquidCents

def installmentInDefault (x : FundingPaymentYear) : Option Nat := do
  guard (dueQuarterly x).isSome
  let liquid ← liquidArrears x
  return max liquid ((quarterlyAnnualCents x+3)/4-x.appliedCentsAfterOlderDue)

def createsFundingLien (x : FundingPaymentYear) :=
  x.coveredBy4021 && x.currentFundedBP < 10000 && x.missedPaymentOn.any Date.valid && x.balanceWithInterest > 1000000

def yearlyInstallmentRows (csec : Bool) (x : FundingPaymentYear) : List Finding :=
  let on := x.previousShortfall
  let annual := quarterlyAnnualCents x
  let missed := installmentInDefault x
  let tax := instructionIf on
  let prior := x.priorTwelveMonthBeforeWaiver
  let preceding := if csec then "Current and previous §412 amounts before waiver."
    else "Prior minimum before waiver. Disregard installment rules in both years."
  [tax "Determine quarter arrears.",
   centsIf (on && missed.isSome) (missed.getD 0) ++ reviewIf (on && missed.isNone) "Verify quarter, full-year period and liquid amounts.",
   centsIf on ((annual+3)/4),
   centsIf on x.appliedCentsAfterOlderDue,
   tax "Interest from due date to actual contribution.",
   tax "Apply payments to oldest unpaid installment first.",
   tax "Use quarterly calendar.",
   countIf on 4,
   optionalDate ((dueQuarterly x).filter (fun _ => on)),
   tax "Determine required amount.",
   shareIf on annual 400,
   centsIf on annual,
   centsIf on (90*x.currentBase) ++ instructionIf on preceding,
   optionalAmount (prior.filter (fun _ => on)),
   instructionIf (on && prior.isNone) "No prior-year option after short year."]

def shortYearQuarterRows (x : FundingPaymentYear) : List Finding :=
  [instructionIf (x.firstMonth.month != 1) "Substitute corresponding fiscal months.",
   instructionIf true "Short plan years follow regulations."]

def liquidityLimitRows (csec : Bool) (x : FundingPaymentYear) : List Finding :=
  let s := x.liquidity
  let covered := x.previousShortfall && s.installmentsAndSizeCovered
  let nonrecurring := exceptionalQuarter s
  let base := 3*(s.adjusted12-if nonrecurring then s.nonrecurringIn12 else 0)
  let pay := instructionIf covered
  let liquid := liquidArrears x
  List.flatten [[centsIf (covered && liquid.isSome) (liquid.getD 0),
   instructionIf covered (if csec then "Outside former §412 small plan exception." else "Outside §430(g)(2)(B) small plan exception."),
   instructionIf x.previousShortfall "Installments required.",
   instructionIf (covered && (shortage s).any (· > 0)) "Quarterly liquidity shortfall.",
   pay "Treat cash deficiency as unpaid through quarter containing due date.",
   centsIf covered x.liquidIncreaseCapCents ++ pay "Limit increase to amount restoring 100% with prior installments and expected accruals.",
   pay "Use statutory cash requirement.",
   optionalAmount ((shortage s).filter (fun _ => covered))],
    if csec then [] else [amountIf covered base,amountIf covered s.liquidAtClose],
    [amountIf covered base,
   amountIf (covered && nonrecurring) s.nonrecurringIn12,
   pay "Include all disbursements including distributions and administrative expenses.",
   amountIf covered s.adjusted12 ++ amountIf covered s.adjusted36,
   ratioIf covered x.currentFundedBP 10000,
   pay "Subtract ratio times annuity purchases, single sums and prescribed disbursements.",
   amountIf covered s.liquidAtClose ++ pay "Include cash, marketable securities and approved liquid assets.",
   pay "Measure three months preceding installment due month.",
   pay "Apply Treasury regulations."]]

def overdueLienRows (csec : Bool) (x : FundingPaymentYear) : List Finding :=
  let lien := createsFundingLien x
  let encumber := instructionIf lien
  let triggerDate := x.missedPaymentOn.filter (fun _ => lien)
  List.flatten [[instructionIf lien "Statutory pension lien triggered.",
   optionalDate x.missedPaymentOn,
   amountIf true x.balanceWithInterest ++ instructionIf true "Trigger only above one million including unpaid earlier amounts and interest.",
   encumber "All property and rights of defaulter and controlled group subject to lien in favor of plan.",
   instructionIf (x.coveredBy4021 && x.currentFundedBP < 10000) "Covered plan with funded percentage under 100.",
   amountIf lien x.aggregateForLien],
    if csec then [encumber "Count years beginning after 1987.",encumber "Count missed due dates including interest."] else [],
    [optionalDate (triggerDate.map (Statute.plusDays 10)) ++ encumber "Notify PBGC by deadline.",
   optionalDate triggerDate ++ encumber "Through end of first year amount test ceases irrespective of later coverage.",
   encumber "Treat as federal taxes under analogous ERISA §4068(c) to (e).",
   encumber "PBGC or its directed sponsor or group member perfects and enforces.",
   encumber "Apply statutory lien definitions."],
    if csec then [] else [encumber "Includes quarterly obligations and liquidity increases."],
    [encumber "Use applicable contribution and installment deadlines.",
     encumber "Aggregate §414(b),(c),(m),(o)."]]

def underpaidPlan : FundingPaymentYear :=
  ⟨⟨2025,1,1⟩,true,125000,some 100000,3,2000000,1500000,shortageCase 1,
   25000000,true,7500,some ⟨2025,10,15⟩,1000000,960000,475,450⟩

theorem lien_needs_more_than_one_million :
    !createsFundingLien underpaidPlan ∧
    createsFundingLien {underpaidPlan with balanceWithInterest := 1000001} ∧
    installmentInDefault underpaidPlan = some 500300 ∧
    dueQuarterly underpaidPlan = some ⟨2025,10,15⟩ := by decide +kernel
end TaxLaw.CorporateEarningsLaw
