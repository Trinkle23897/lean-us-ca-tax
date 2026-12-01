import TaxLaw.ReviewProcedureCommon
import TaxLaw.ExciseCollectionSafeguards
import TaxLaw.RevisionOfJointTaxes
import TaxLaw.StatePreparerSanctions
import California.Interpretation

namespace TaxLaw.ReviewProcedure
open Lean StateProcedureLaw
open California (Date)

def railFee (x : Demand) := if feeRequired x then x.reasonableCostCents else 0
def costRecovery (x : Demand) : Findings :=
  let warned := Procedure.warned (costBasis x)
  [showIf true (.finding "Unpaid amount and qualifying mailed warning since January 1, 2011" warned),
   showIf (warned && Procedure.excused x.cause) (.duty "Relieve the fee for reasonable cause beyond control despite ordinary care and without willful neglect."),
   showIf (Procedure.filingOutstanding x.cause) (.duty "File the facts supporting relief under penalty of perjury."),
   showIf true (.cents (railFee x)),
   showIf (feeRequired x && !amountPermitted true x)
     (.units "signed correction to proposed fee, cents" ((railFee x : Int)-x.proposedFeeCents)),
   showIf (feeRequired x) (.barred "Accrual of interest on the recovery fee")]

def railFeeRule := ReviewEvidence.rule costRecovery ordinaryDemand

theorem equal_cost_even_when_proposed_lower :
    railFee ordinaryDemand = 1100 ∧
    railFee {ordinaryDemand with proposedFeeCents := 1200} = 1100 ∧
    railFee {ordinaryDemand with warnsOfCollectionFee := false} = 0 ∧
    railFee {ordinaryDemand with cause := ⟨true,true,false,true,true⟩} = 0 := by decide +kernel

def requestsClearance (q : JointTaxAccount) :=
  reportableIncome q > 15000000 || annualJointDebt q - paidBeforeRelief false q > 750000

def courtClearance (q : JointTaxAccount) : Findings :=
  let joint := unpaidJointDebt false q
  let income := reportableIncome q
  let allocated := joint && income > 0
  let relief := spouseReduction false q
  let required := allocated && requiresCertificate q
  let certified := q.order.any (·.certificateObtainedAndFiledInCourt)
  [showIf (joint && !allocated) (.missing "Positive reportable gross income for the allocation."),
   showIf allocated (.units "balance owed for the year, cents" (annualJointDebt q - paidBeforeRelief false q)),
   showIf allocated (.ratio relief.num (100*relief.den)),
   showIf allocated (.finding "RTC §19006(b)(2)(D) requires clearance for this year's order" required),
   showIf (joint && requestsClearance q) (.duty "FTB Publication 714 directs a written TRCC request before seeking court relief."),
   showIf (required && !certified) (.barred "Giving effect to the order before obtaining FTB clearance and filing it with the court"),
   showIf allocated (.finding "Order effective under §19006(b)" (eligibleCourtOrder q))]

def clearanceRule := ReviewEvidence.rule courtClearance jointRevisionExample

theorem owed_and_relieved_are_different :
    requestsClearance jointRevisionExample = true ∧ requiresCertificate jointRevisionExample = false ∧
    spouseReduction false jointRevisionExample = 750000 ∧
    requiresCertificate {jointRevisionExample with taxDueCents := 1250005} = true := by decide +kernel

-- PATH Act §210 (enacted Dec. 18, 2015) changes §6694(b), not §6694(a).
def preparerVintage (x : PreparerCorrection) : Option Date := do
  guard (x.liabilityYearBegan ≥ 2010 && x.preparedOn.valid && x.preparedOn.stamp > 20110101 &&
    x.liabilityYearBegan ≤ x.preparedOn.year)
  California.Construction.specifiedDate x.liabilityYearBegan

def preparerRates (x : PreparerCorrection) : Findings :=
  let vintage := preparerVintage x
  let applicable := vintage.isSome && x.taxPreparer7701a36
  let statutory := statePreparerAssessment false x
  let table := statePreparerAssessment true x
  let penalty := applicable && !statutory.abateAndRefundAmountsPaid
  let diverge := penalty && statutory != table
  [showDate vintage "Taxable year and preparation date for the §19166 version and incorporated IRC.",
   showIf penalty (.units "ordinary percentage" 50),
   showIf penalty (.units "willful or reckless percentage" (if vintage.any (·.stamp ≥ 20151218) then 75 else 50)),
   showIf penalty (.units "ordinary penalty under incorporated text, cents" statutory.initialOrdinaryCents),
   showIf penalty (.units "willful or reckless charge net of ordinary payments, cents" statutory.additionalRecklessCentsAfterPaidOrdinary),
   showIf diverge (.units "FTB 1024 ordinary amount, cents" table.initialOrdinaryCents),
   showIf diverge (.units "FTB 1024 additional amount, cents" table.additionalRecklessCentsAfterPaidOrdinary),
   showIf diverge (.reference "RTC §§18402, 17024.5, 23051.5 and 19166; IRC §6694(a),(b). FTB 1024 prints different percentages."),
   showIf (applicable && statutory.abateAndRefundAmountsPaid) (.duty "Abate and refund the penalty after final determination of no understatement.")]

def preparerRule := ReviewEvidence.rule preparerRates challengedPreparer

def recklessYear (year : Nat) : PreparerCorrection :=
  {challengedPreparer with
    liabilityYearBegan := year,
    facts := {challengedPreparer.facts with feeIncome := 10000, willfulOrRecklessCaused := true}}

theorem conformity_changes_reckless_rate :
    preparerVintage (recklessYear 2024) = some ⟨2015,1,1⟩ ∧
    preparerVintage (recklessYear 2025) = some ⟨2025,1,1⟩ ∧
    (statePreparerAssessment false (recklessYear 2024)).additionalRecklessCentsAfterPaidOrdinary = 500000 ∧
    (statePreparerAssessment false (recklessYear 2025)).additionalRecklessCentsAfterPaidOrdinary = 750000 ∧
    (statePreparerAssessment false (recklessYear 2025)).initialOrdinaryCents = 500000 :=
  by decide +kernel
end TaxLaw.ReviewProcedure
