import TaxLaw.OtherYearInstallments

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open CodeConstructionLaw (clause)

structure FederalPeriod where
  year : FederalDepositYear
  period : DepositPeriod
  returnFiled : Bool
  otherYear : Option CompanyFilingSpan := none
  deriving Repr, FromJson, ToJson
structure FederalQuarter where
  scenario : FederalPeriod
  account : Option FederalEstimatedPayments
  dated : Option OtherYearDates
  report : Option InstallmentCost
  projection : PeriodProjection
  cumulativeRequiredBefore : Nat
def summarizeQuarter (q : FederalPeriod) : FederalQuarter :=
  let y := q.year
  let i := q.period.n
  let a := if q.otherYear.isNone && (q.returnFiled || y.quick.isNone) then federalDepositAccount y else none
  let d := q.otherYear.bind (fun span =>
    if estimateBaseValid y.current then otherYearDates span (estimateClass y.current)
      (Advance.amount (withCAMTRelief y.current) false) else none)
  let projected := atPeriod ((a.map (·.periodicCalculations)).getD []) i
  let required := (a.map (·.requiredCents)).getD zeroPayments
  ⟨q,a,d,a.bind (fun b => b.payments.installments[i.val]?),projected,
    Advance.cumulative required i - Advance.part required i⟩
def FederalQuarter.kind (p : FederalQuarter) := estimateClass p.scenario.year.current
def FederalQuarter.index (p : FederalQuarter) := p.scenario.period.n
def FederalQuarter.ends (p : FederalQuarter) :=
  if p.scenario.otherYear.isSome then p.dated.map (·.endOfPenalty)
    else some (interestEnds false p.kind)
def FederalQuarter.checkInput (p : FederalQuarter) :=
  reviewIf (p.account.isNone && p.dated.isNone)
    "Check company status, tax bases, dates, adjustments, three-year history and elected periods."
def datesForFiling (p : FederalQuarter) :=
  let i := p.index
  optionalDate (p.report.map (·.statutory)) ++ optionalDate (p.report.map (·.timely)) ++
    optionalDate (p.dated.bind (fun d => d.nominal[i.val]?)) ++ optionalDate (p.dated.bind (fun d => d.timely[i.val]?))
def spanRegular (p : FederalQuarter) : Option (Nat × Nat) := do
  let dates ← p.dated
  let y := p.scenario.year
  let h := y.account
  guard (p.kind == .ordinary && h.threeYearTestsAndPaymentCreditDatesVerified)
  ordinarySpanShare dates h.past (Advance.amount (withCAMTRelief y.current) false) p.index.val
def quarterlyPaymentFindings (q : FederalQuarter) : List Finding :=
  let a := q.account
  let p := q.report
  let unpaid := p.map (·.shortfallCents)
  let span := spanRegular q
  let fraction := span.getD (0,1)
  let k := q.index
  let h := q.scenario.year.account.past
  let allowed := Advance.priorAllowed h
  let large := a.any (·.largeCompanyRule)
  let annual := a.map (·.taxAfterRelief)
  let standard := a.map (·.regularTargetCents)
  let regularPrior := q.kind != .sCorporation && a.isSome
  [optionalCents (a.map (·.payments.estimatedPenaltyCents)) ++ q.checkInput ++
     reviewIf (q.dated.any (fun d => !d.nominal.isEmpty)) "Apply fiscal or short-period interest and credit rules separately.",
   instructionIf a.isSome "Underpayment interest under §6621 at 7% through March 2026 and 6% the next quarter.",
   optionalCents unpaid,chargedDates p,
   instructionIf a.isSome "Compute the shortfall and duration separately for each installment.",
   optionalCents unpaid,optionalCents (p.map (·.requiredCents)),optionalCents (p.map (·.appliedTimelyCents)),
   chargedDates p,optionalDate q.ends,chargedDates p,
   instructionIf a.isSome "Credit receipts to the oldest unpaid installments first.",
   instructionIf (a.isSome || q.dated.isSome) "Use installment due dates for the year.",
   instructionIf a.isSome "Four required installments in a full year.",
   datesForFiling q,
   instructionIf a.isSome "Determine the regular annual payment and any large-company recapture.",
   optionalCents (standard.map (fun v => Advance.part v k)) ++ shareIf span.isSome fraction.1 fraction.2,
   optionalCents (standard.map (·.sum)),
   optionalAmount annual ++ instructionIf annual.isSome
     (if q.scenario.returnFiled then "Tax shown for this year, after relief." else "Actual tax for this year, after relief."),
   amountIf (regularPrior && allowed && (!large || k == 0)) h.annualLiability,
   instructionIf (regularPrior && !allowed) "Preceding return fails the 12-month or positive-liability requirement.",
   instructionIf (large && k != 0) "Use current tax after the first installment.",
   optionalCents ((standard.filter (fun _ => large && k == 0)).map (·.first)) ++
     optionalCents ((a.filter (fun _ => large && k == 1)).map (fun t => 25*t.taxAfterRelief-t.regularTargetCents.first))]

def annualPaymentFindings (q : FederalQuarter) : List Finding :=
  let k := q.index
  let p := q.projection
  let annual := p.annual
  let previous := q.cumulativeRequiredBefore
  let regular := ((q.account.map (·.regularTargetCents)).getD zeroPayments)
  let remaining := Advance.cumulative regular k-previous
  let lower := (annual.any (fun a => a.cumulativeTargetCents-previous < remaining) ||
               p.seasonal.any (fun a => a.cumulativeTargetCents-previous < remaining))
  let theory : EstimateRegime := ⟨false,q.kind,false,0⟩
  let doc := if q.scenario.otherYear.isSome then none else q.scenario.year.account.methods.annual
  [instructionIf lower "A lower established annualized or seasonal installment applies.",
   optionalCents ((q.report.filter (fun _ => lower)).map (·.requiredCents)),
   centsIf q.account.isSome (remaining-Advance.part regular k),
   optionalCents (annual.map (fun a => a.cumulativeTargetCents-previous)),
   optionalCents (annual.map (·.cumulativeTargetCents))] ++ standardProjectionRows theory doc ++
  [centsIf annual.isSome previous,
   instructionIf annual.isSome "Annual income measure, installment fraction and modified income.",
   exactIncome (annual.map (·.incomeNumeratorDenominator)) ++ exactIncome (annual.map (·.adjustedBooksOrAMTI)) ++
    exactIncome (annual.map (·.modifiedIncome)),
   instructionIf annual.isSome s!"Apply {percentThrough false k}% cumulatively.",
   exactIncome (annual.map (·.modifiedIncome)) ++ instructionIf annual.isSome "Use §59A(c)(1) modified taxable income."] ++
  alternativeProjectionRows theory doc
def seasonalPaymentFindings (q : FederalQuarter) : List Finding :=
  let s := q.projection.seasonal
  let method := q.scenario.year.account.methods.seasonal
  let previous := q.cumulativeRequiredBefore
  [optionalCents (s.map (fun a => a.cumulativeTargetCents-previous)),
   optionalCents (s.map (·.cumulativeTargetCents)),centsIf s.isSome previous,sixMonthsFinding method,
   instructionIf s.isSome "Compute the adjusted seasonal base and scale the tax."] ++ seasonBasisRows s ++
  [instructionIf method.isSome "The Secretary may prescribe special rules for new companies and reorganizations."]
def annualOwnerFindings (p : FederalQuarter) : List Finding :=
  let k := p.index
  let date := p.projection.annual
  let spec := if date.isSome then p.scenario.year.account.methods.annual else none
  let elected := (spec.map (·.elected951ForYear)).getD []
  let noncontrolling := elected.filter (fun x => eitherShare x.openingOwnership958 ≤ 5000)
  let use := !elected.isEmpty
  [instructionIf (date.isSome && !use) "Count §951(a) income and attributable credits on partnership timing.",
   instructionIf use "Apply the election for the year.",instructionIf use "Replace partnership timing with ratable receipt.",
   centsIf use (foreignRatable k elected false) ++ centsIf use (foreignRatable k elected true) ++
    instructionIf use (if k.val < 2 then "Use 2023 items for the first two installments." else "Use 2024 items for the last two."),
   centsIf (!noncontrolling.isEmpty) (foreignRatable k noncontrolling false),
   instructionIf use "Test opening §958(a) and (b) ownership by vote or value. Use 115% for control over half and 100% otherwise."] ++
  reitTimingRows (spec.bind (fun x => x.periods[k.val]?))
end TaxLaw.CorporateEarningsLaw
