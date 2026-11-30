import TaxLaw.PastDuePensionInstallments
import TaxLaw.AmortizationInMultiemployerPlans

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan RetirementLaw California

structure LowerEntryAccount where
  everyYearAtLeastEntryAgeNormal : Bool
  unitNormal : Nat
  accruedPV : Nat
  priorCharges : Nat
  priorCredits : Nat
  interestDebit : Int
  deriving Repr, ToJson, FromJson

def alternativeCharges (l : StandardLedger) (z : LowerEntryAccount) :=
  min z.unitNormal l.normalCost + (z.accruedPV-l.marketAssets) + (z.priorCredits-z.priorCharges)

def alternativeGap (l : StandardLedger) (z : LowerEntryAccount) :=
  let net := Int.ofNat (z.priorCharges+alternativeCharges l z) + z.interestDebit -
    Int.ofNat (z.priorCredits+l.cashContributed)
  net.toNat

structure CooperativePension where
  ledger : StandardLedger
  alternative : Option LowerEntryAccount
  entryNormalIfSpreadMethod : Option Nat
  fundingAssetsOpening : Nat
  fundingLiabilityOpening : Nat
  certificateReceived : Date
  recoveryYearsNecessary : Nat
  wasInRecovery : Bool
  ordinaryIncreaseInLiability : Nat
  contributionBeyondRequired : Nat
  previousGroupUnfundedVested : Nat
  changeReducesShortfall : Nat
  liabilityBeforeChange : Nat
  previousServicePhaseYears : Option Nat
  payments : FundingPaymentYear
  deriving Repr, ToJson, FromJson

def assumptionApproval433 (q : CooperativePension) :=
  let d := q.changeReducesShortfall
  q.previousGroupUnfundedVested > 50000000 && (d > 50000000 || (d > 5000000 && 20*d ≥ q.liabilityBeforeChange))

def fundedAtOpening (q : CooperativePension) :=
  if q.fundingLiabilityOpening == 0 then 10000 else 10000*q.fundingAssetsOpening/q.fundingLiabilityOpening

def ordinaryCoopGap (x : CooperativePension) :=
  let l := x.ledger
  let regular := limitedDeficit l (standardBook l l.cashContributed)
  min regular ((x.alternative.map (alternativeGap l)).getD regular)

def annualRestorationFloor (x : CooperativePension) :=
  x.entryNormalIfSpreadMethod.getD x.ledger.normalCost - x.ledger.cashContributed

def cooperativeBook (x : CooperativePension) : Book :=
  let n := ordinaryCoopGap x
  let bp := fundedAtOpening x
  ⟨if bp < 8000 then max n (annualRestorationFloor x) else n,0,bp⟩

def cooperativeGap (x : CooperativePension) : Option Nat :=
  if x.ledger.calculationApproved && x.alternative.all (·.everyYearAtLeastEntryAgeNormal)
  then some (deficit (cooperativeBook x)) else none

def csecAccountRows (x : CooperativePension) : List Finding :=
  let l := x.ledger
  let y := x.payments
  let a := x.alternative
  let cash := l.cashContributed
  let mid := y.federalMidTermBP
  let plan := y.ordinaryInterestBP
  let on := y.previousShortfall
  let rule := instructionIf true
  let alt := instructionIf a.isSome
  List.flatten [ledgerHeader true l cash (cooperativeGap x),
    [ratioIf true (max (2*plan) (3*mid)) 20000 ++ rule "For waiver amortization and extensions.",
   ratioIf true (3*mid) 20000,
   ratioIf true plan 10000,
   rule "Continue pre-2014 §104 schedules without duplicate amortization."],
    valuationPrinciples true,
    [rule "Preserve pre-PPA methods.",
   rule "Obtain approval of year and method changes.",
   instructionIf (assumptionApproval433 x) "Treasury approval required to change current liability assumptions outside subsection (h)(3).",
   rule "Apply joint threshold tests.",
   rule "Limited to CSEC.",
   amountIf true x.previousGroupUnfundedVested ++ rule "More than 50 million for covered underfunded plans of all sponsors and groups.",
   amountIf true x.changeReducesShortfall ++ rule "More than 50 million reduction or over five million and at least five percent after rate and mortality changes."],
    fullFundingRows l (standardBook l cash),valuationTimingRows l,
    [rule "Apply following contribution period.",
   dateIf y.firstMonth.valid (ISO.afterMonths y.firstMonth 12),
   dateIf y.firstMonth.valid (ISO.afterMonths {y.firstMonth with day := 15} 20),
   rule "Timely later contribution deemed paid at prior close.",
   rule "Project scheduled increases under §413(a) agreement.",
   countIf true 10 ++ rule "Maximum extension on Secretary finding ERISA purpose and adequate protection.",
   rule "Denial threatens voluntary continuation.",
   rule "Alternatively denial substantially curtails benefits or compensation.",
   instructionIf (a.any (·.everyYearAtLeastEntryAgeNormal)) "Alternative account permitted.",
   optionalAmount (a.map (alternativeGap l)),
   optionalAmount (a.map (alternativeCharges l)),
   optionalAmount (a.map (fun z => min z.unitNormal l.normalCost)),
   optionalAmount (a.map (fun z => z.accruedPV-l.marketAssets)),
   optionalAmount (a.map (fun z => z.priorCredits-z.priorCharges)),
   amountIf a.isSome cash,
   alt "Apply subsection (b)(5) interest.",
   ratioIf on (max (7*mid) (4*plan)) 40000 ++ instructionIf on "Use higher rate for period of installment underpayment if prior current funding below 100%.",
   ratioIf on (7*mid) 40000,
   ratioIf on plan 10000],
    yearlyInstallmentRows true y,liquidityLimitRows true y,shortYearQuarterRows y,overdueLienRows true y]

def csecRecoveryRows (x : CooperativePension) : List Finding :=
  let rule := instructionIf true
  let years := x.previousServicePhaseYears
  let initial := instructionIf years.isSome
  let b := cooperativeBook x
  let recover := restoration b
  let plan := restore ⟨b,x.certificateReceived,x.wasInRecovery,x.recoveryYearsNecessary⟩
  let lastDay := match plan with
    | some (.adoptOrUpdate _ _ day _) => some day
    | _ => none
  let need := x.ordinaryIncreaseInLiability-x.contributionBeyondRequired
  [rule "Use prescribed current liability and percentages.",
   rule "Include all employee and beneficiary liabilities.",
   rule "Recognize unpredictable contingent benefits only on event.",
   rule "Exempt predictable conditions.",
   rule "Age, service, pay, death or disability.",
   rule "Other reliably predictable events.",
   rule "Interest at §430 third segment rate.",
   rule "Mortality based on experience, trends and independent studies.",
   rule "Review at least every five years.",
   rule "Disability table exception.",
   rule "After 1995 separate pre-1995 and later disability tables.",
   rule "Later table requires Title II disability.",
   initial "Phase service before participation. Disregard phase for 90% full funding floor.",
   ratioIf years.isSome (min 5 (years.getD 0)) 5,
   initial "Apply conditions as of first participation.",
   initial "No earlier employer or controlled group DB accrual.",
   initial "Entered in post-1987 year.",
   initial "Prior service exceeds minimum for eligibility.",
   rule "Consent required to revoke opt-out.",
   ratioIf true x.payments.currentFundedBP 10000,
   rule "Use subsection (c)(2) assets.",
   rule "Divide by current liability.",
   instructionIf recover "Restoration overrides regular rules.",
   optionalAmount (cooperativeGap x),
   amountIf true (ordinaryCoopGap x),
   amountIf recover (annualRestorationFloor x),
   optionalAmount (x.entryNormalIfSpreadMethod.filter (fun _ => recover)),
   amountIf recover need ++ instructionIf (recover && need>0) "Block nonmandatory liability increases pending additional cash. Cure from later of amendment date or opening.",
   optionalDate lastDay ++ countIf recover (max 7 x.recoveryYearsNecessary) ++ instructionIf (recover && x.wasInRecovery) "Update written plan to 100% annually." ++ instructionIf (recover && !x.wasInRecovery) "Adopt written recovery plan to 100%." ++ reviewIf (recover && lastDay.isNone) "Verify certificate date.",
   dateIf x.payments.firstMonth.valid (Statute.plusDays 89 x.payments.firstMonth) ++ rule "Actuary certifies opening status by day 90.",
   rule "May estimate liability based on prior year.",
   rule "Estimate anticipated preceding-year contributions.",
   rule "Include these in opening funded ratio.",
   rule "Apply separate restoration definitions.",
   instructionIf recover "Opening funding below 80%.",
   ratioIf (x.fundingLiabilityOpening>0) x.fundingAssetsOpening x.fundingLiabilityOpening,
   amountIf true x.fundingAssetsOpening,
   amountIf true x.fundingLiabilityOpening,
   rule "Opening earned and accrued PV using plan rate before special waiver adjustment.",
   rule "Use Treasury spread gain definition.",
   rule "Sponsor is maintaining association, joint board, committee or similar representative group."]

def allCooperativeFunding (x : CooperativePension) :=
  csecAccountRows x ++ csecRecoveryRows x

def charitableRestoration (assets : Nat) : CooperativePension :=
  ⟨basicFundingExample,some ⟨true,64000,950000,12000,26000,1000⟩,some 115000,
    assets,1000000,⟨2025,3,15⟩,6,true,25000,14000,70000000,10000000,200000000,some 3,underpaidPlan⟩

theorem recovery_overrides_lower_account :
    cooperativeGap (charitableRestoration 799999) = some 40000 ∧
    cooperativeGap (charitableRestoration 800000) = some 0 ∧
    assumptionApproval433 (charitableRestoration 800000) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
