import TaxLaw.ReadingEveryParagraph
import TaxLaw.NettingPartnershipAdjustments
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive AdjustmentEvent where
 | final6234 | filedAAR | mailedFPA
 deriving Repr,ToJson,FromJson,DecidableEq

inductive AuditOutcome where
 | check (result : Bool)
 | instruct (rule : String)
 | deadline (nominal : Option Date)
 | days (count : Nat)
 | forever
 | cents (amount : Int)
 | scaledCents (tenThousandths : Int)
 | components (cents : List Nat)
 | rateBps (points : Nat)
 | year (index : Nat)
 | dateOrTimeFactsNeeded
 deriving Repr,DecidableEq,ToJson

structure ReviewedYear where
  reviewedYear : Nat
  event : AdjustmentEvent
  fiscalYearContainingEvent : Nat
  applicableRates : RateYear
  ledgers : List AdjustmentLedger
  effective6226 : Bool
  -- Day 1 is the beginning of the period. Use the legally effective
  -- filing day after any applicable general timing rules.
  submissionDayOfPeriod : Option Nat
  agreedExtraDays : Nat
  irsApproved : Bool
  attributeTreatmentDisregarded : Bool
  deriving Repr,ToJson,FromJson

def window6225 (y : ReviewedYear) : ModificationWindow :=
  ⟨y.submissionDayOfPeriod.any (fun n => 1≤n && n≤270+y.agreedExtraDays),y.irsApproved,
    y.event == .filedAAR⟩

def reviewImputed (y : ReviewedYear) := imputed y.applicableRates (window6225 y) y.ledgers

inductive ImputedPayment where
 | payInAdjustmentYear (e : AuditElection) (y : ReviewedYear)
 deriving Repr,ToJson,FromJson

def imputedPlan : ImputedPayment → Plan AuditOutcome
 | .payInAdjustmentYear e y =>
    let main := !optedOut e && !y.effective6226
    let value := reviewImputed y
    let window := window6225 y
    let modified := main && approvedModification window
    let settlement := modified && !window.specialTierOrAAR && (y.ledgers.map returnedShare).sum>0
    let items := y.ledgers.flatMap (·.items)
    let rs := y.ledgers.map (·.relief)
    let proofs := rs.flatMap (·.affectedPartners)
    ⟨"US:6225",[
    [clause True False (.check (main))],
    [clause (main ∧ value>0) False (.scaledCents value),
     clause (main ∧ value>0) False (.instruct "Pay in the adjustment year under section 6232.")],
    [clause (main ∧ value=0) window.specialTierOrAAR (.instruct "Account in the adjustment year under the applicable procedures.")],
    [clause main False (.year y.reviewedYear)],
    [clause main False (.scaledCents value)],
    [clause main False (.components (y.ledgers.map positiveBase))],
    [clause main False (.rateBps (highestBBA y.applicableRates))],
    [clause True False (.check (items.any (fun i => i.reallocation && i.deltaCents<0)))],
    [clause main False (.instruct "Net separately by section 702(a) and other required categories and subgroups.")],
    [clause True False (.check (items.any (fun i => i.deltaCents<0 && i.limitedIfNegative)))],
    [clause True False (.check (items.any (fun i => i.deltaCents<0)))],
    [clause True False (.check (items.any (fun i => i.limitedIfNegative)))],
    [clause True False (.check (items.any (fun i => i.deltaCents<0 && i.limitedIfNegative && !i.irsAllowsLimitedOffset)))],
    [clause True False (.instruct "Treasury must establish procedures to modify imputed underpayments.")],
    [clause True False (.check (proofs.any (fun s => returnMethod s)))],
    [clause True False (.check (proofs.any (fun s => s.returnsIncludingAttributeYears && !s.isOnlyAARorTrackingReport)))],
    [clause True False (.check (proofs.any (fun s => s.allItemsAndAttributesAccounted)))],
    [clause True False (.check (proofs.any (fun s => s.taxPaid)))],
    [clause settlement False (.components (y.ledgers.map returnedShare))],
    [clause True False (.check (proofs.any (fun s => agreementMethod s)))],
    [clause True False (.check (proofs.any (fun s => s.taxPaid)))],
    [clause True False (.check (proofs.any (fun s => s.alternativeAttributeAgreement)))],
    [clause True False (.check (proofs.any (fun s => s.alternativeDataSupplied)))],
    [clause True False (.check (y.ledgers.any (fun g => g.items.any (·.reallocation) && returnedShare g>0)))],
    [clause settlement False (.instruct "Exclude sections 6501 and 6511 for these modification returns and payments.")],
    [clause settlement False (.instruct "Bind partner tax attributes for the year ending with the reviewed year and other affected years."),
     clause (settlement ∧ y.attributeTreatmentDisregarded) False (.instruct "Treat violation as inconsistency under 6222.")],
    [clause True False (.check (proofs.any (fun s => settlesPortion s)))],
    [clause True False (.check (proofs.any (fun s => s.ownershipChainInformationComplete)))],
    [clause True False (.check (proofs.any (fun s => s.intermediariesComplyAsRequired)))],
    [clause main False (.instruct "Include S corporations and their shareholders in ownership-chain rules.")],
    [clause True False (.check (proofs.any (fun s => s.isOnlyAARorTrackingReport)))],
    [clause modified False (.components (rs.map (·.demonstratedTaxExemptShareCents)))],
    [clause modified False (.components (rs.map lowerShare))],
    [clause True False (.check (rs.any (fun r => r.lowerRateBasis == .cCorp)))],
    [clause True False (.check (rs.any (fun r => r.lowerRateBasis  !=  .none && r.lowerRateBasis  !=  .cCorp)))],
    [clause modified False (.instruct "Highest applicable rate on that income and taxpayer is the floor. Treat S corporations as individuals for gain or qualified dividend rates.")],
    [clause True False (.check (rs.any (fun r => !r.varyingSharesOverMultipleItems)))],
    [clause True False (.check (rs.any (fun r => r.varyingSharesOverMultipleItems)))],
    [clause True False (.check (rs.any (fun r => r.passive.partnership469k2)))],
    [clause modified False (.components (rs.map (fun t => passiveShare t.passive)))],
    [clause (modified ∧ rs.any (fun t => passiveShare t.passive>0)) False (.instruct "Allocate this net decrease to the specified partners in the adjustment year.")],
    [clause main False (.components (rs.map (fun t => specifiedLoss t.passive)))],
    [clause main False (.components (rs.map (·.passive.reviewedLossCents)))],
    [clause main False (.components (rs.map (·.passive.adjustmentYearLossCents)))],
    [clause True False (.check (rs.any (fun r => specifiedPartner r.passive)))],
    [clause True False (.check (rs.any (fun r => r.passive.partnerAllYears)))],
    [clause True False (.check (rs.any (fun r => r.passive.within469a2AllYears)))],
    [clause True False (.check (rs.any (fun r => specifiedLoss r.passive>0)))],
    [clause True False (.check (rs.any (fun r => r.passive.specifiedLossThroughout)))],
    [clause True False (.instruct "Treasury may prescribe additional modification procedures."),
     clause modified False (.components (rs.map (·.discretionaryReductionCents)))],
    [clause main window.specialTierOrAAR (.days (270+y.agreedExtraDays)),
     clause True False (.check (window.within270DayPeriodOrAgreedExtension))],
    [clause True False (.check (modified))],
    [clause main window.specialTierOrAAR (.instruct "Treasury must provide procedures for modifying adjustments without an imputed underpayment.")],
    [clause main False (.instruct "Use partnership tax years, including fiscal years.")],
    [clause main False (.year y.reviewedYear)],
    [clause main False (.year y.fiscalYearContainingEvent)],
    [clause (main ∧ y.event = .final6234) False (.year y.fiscalYearContainingEvent)],
    [clause (main ∧ y.event = .filedAAR) False (.year y.fiscalYearContainingEvent)],
    [clause (main ∧ y.event = .mailedFPA) False (.year y.fiscalYearContainingEvent)]]⟩

def shiftedProfit (filed : Nat) : ReviewedYear :=
 ⟨2025,.mailedFPA,2027,bba2025,[earningsMoved,creditRestored],false,some filed,0,true,false⟩

theorem extended_only_with_consent :
   reviewImputed (shiftedProfit 270)=230000*10000 ∧
   reviewImputed (shiftedProfit 271)=390000*10000 ∧
   reviewImputed {shiftedProfit 271 with agreedExtraDays:=1}=230000*10000 := by decide +kernel


abbrev ImputedPaymentOutcome := Judgments AuditOutcome
abbrev reviewYearAggregateRule := readPlan imputedPlan

theorem reviewYearAggregate_cases (k : String) (x : ImputedPayment) (v : ImputedPaymentOutcome) :
    resolve (reviewYearAggregateRule k) x=some v ↔ permits (reviewYearAggregateRule k) x v :=
  prescribed_effect (reviewYearAggregateRule k) x v
end TaxLaw.HouseholdCreditsLaw
