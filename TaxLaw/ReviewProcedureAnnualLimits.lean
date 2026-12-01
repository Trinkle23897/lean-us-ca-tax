import TaxLaw.ReviewProcedureCommon
import TaxLaw.SettlementVoting
import TaxLaw.PersonalFilingForms
import TaxLaw.DelinquentExciseReturns

namespace TaxLaw.ReviewProcedure
open Lean StateProcedureLaw
open California (Date)

-- DIR California CPI, All Urban Consumers, June, multiplied by 1000.
-- FTB Notice 2020-03, note 1, supplies the independently published base.
def juneCCPI : PriceHistory :=
  ⟨[(2003,189900),(2004,195800),(2005,201300),(2006,210900),(2007,217404),
    (2008,228324),(2009,224994),(2010,227113),(2011,233285),(2012,237781),
    (2013,241926),(2014,247228),(2015,250404),(2016,255576),(2017,262286),
    (2018,272462),(2019,280956),(2020,284835),(2021,297447),(2022,322043),
    (2023,332035),(2024,342856),(2025,353044),(2026,364969)],[]⟩

def noticeCeiling (d : Date) (history : PriceHistory) : Option Nat := do
  guard (d.valid && d.year ≥ 2020)
  let years := (List.range (d.year-2020)).map (2020 + ·)
  let result ← years.foldlM (adjustedCeiling history.juneDIR true) (initialCeiling 11500 2019)
  return result.dollars

def settlementEvidence (q : DisputedSettlement) : Findings :=
  let day := settlementDay .franchise q
  let reduction := disputedReduction q
  let eligible := disputeInScope "19442" q && day.valid
  let cap := noticeCeiling day q.indexes
  let fromStart := (limitAtSettlement .franchise day q.indexes).map (·.dollars)
  let threshold := if day.year < 2020 then fromStart else cap
  let passes := fun (n : Nat) => decide (reduction ≤ 100*n)
  let difference := (threshold.map passes != fromStart.map passes) && threshold.isSome && fromStart.isSome
  [showIf eligible (.units "principal and penalty reduction, cents" reduction),
   showIf (eligible && cap.isSome) (.units "notice-based indexed threshold, dollars" (cap.getD 0)),
   showIf (eligible && fromStart.isSome) (.units "reconstruction using the 2003 base, dollars" (fromStart.getD 0)),
   showIf (eligible && threshold.isNone) (.missing "Unique positive June index levels from the relevant base through the preceding June."),
   showIf (eligible && threshold.isSome) (.finding "Within the joint approval limit using the applicable base and supplied series"
     (reduction > 0 && threshold.any passes)),
   showIf (eligible && difference) (.conflict "Reindexing from 2003 and from the FTB's published 2020 base gives different classifications. Check the FTB limit for this year."),
   showIf (eligible && day.year ≥ 2020)
     (.reference "FTB Notice 2020-03 note 1 publishes $11,500 for 2020. Later calculations use June-to-June ratios with $100 rounding.")]

def settlementRule := ReviewEvidence.rule settlementEvidence {disputeExample with indexes := juneCCPI}
set_option maxRecDepth 30000 in
theorem transmitted_indexes_and_published_base :
    noticeCeiling ⟨2025,1,1⟩ disputeExample.indexes = none ∧
    noticeCeiling ⟨2025,1,1⟩ juneCCPI = some 14000 ∧
    (limitAtSettlement .franchise ⟨2025,1,1⟩ juneCCPI).map (·.dollars) = some 13600 ∧
    noticeCeiling ⟨2025,1,1⟩ {juneCCPI with juneDIR := (2023,1) :: juneCCPI.juneDIR} = none ∧
    disputedReduction disputeExample > 1400000 := by decide +kernel

inductive ShortCredit where
  | renter | calEITC | youngChild | fosterYouth | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure CaliforniaShortForm where
  year : Nat
  status : TaxableYear.Filing
  wagesSalariesAndTips : Nat
  taxableInterestDividendsAndPensions : Nat
  taxableGrantsOnW2 : Nat
  mutualFundGainsBox2a : Nat
  -- Exclude permitted nontaxable PFL, 1099-G unemployment, Social
  -- Security and Tier 1–2 railroad benefits from total income.
  anyOtherIncomeType : Bool
  outsideCaliforniaSource : Bool
  allFilersFullYearResidents : Bool
  anyFilerBlind : Bool
  dependents : Nat
  anyFilerClaimable : Bool
  adjustmentsOrItemization : Bool
  paymentsOutsideW2Or1099RWithholding : Bool
  credits : List ShortCredit
  otherExemptions : Bool
  deriving Repr, ToJson, FromJson

def shortFacts (q : CaliforniaShortForm) : TaxableYear.IncomeType :=
  let wages := q.wagesSalariesAndTips
  let minimum := if q.status == .single then 5256 else 10962
  ⟨wages + q.taxableInterestDividendsAndPensions, q.taxableGrantsOnW2 + q.mutualFundGainsBox2a,
   q.status, q.allFilersFullYearResidents && !q.anyFilerBlind, q.dependents, q.anyFilerClaimable,
   q.anyFilerClaimable && wages < minimum,
   !q.anyOtherIncomeType && !q.outsideCaliforniaSource && !q.paymentsOutsideW2Or1099RWithholding &&
     !q.credits.contains .other && !q.otherExemptions, !q.adjustmentsOrItemization, true⟩

def shortScreen (q : CaliforniaShortForm) : Findings :=
  let x := shortFacts q
  let ok := TaxableYear.filingGuide x
  let guide := q.year == 2025
  [showIf (q.year ≥ 2005) (.finding "Income and status within §19582.5(a)–(b)" (TaxableYear.legalBand x)),
   showIf (!guide) (.missing "Form 540 2EZ booklet for this tax year."),
   showIf guide (.units "2025 booklet total income, dollars" (TaxableYear.guideIncome x)),
   showIf guide (.finding "Passes 2025 dependent and modified-standard-deduction restrictions" (TaxableYear.dependentRule x)),
   showIf guide (.finding "Within the 2025 Form 540 2EZ instructions" ok),
   showIf (guide && !ok) (.reference (if q.allFilersFullYearResidents then "FTB Form 540" else "FTB Form 540NR"))]

def singleWithDistribution : CaliforniaShortForm :=
  ⟨2025,.single,98000,2000,0,1,false,false,true,false,0,false,false,false,[],false⟩
def shortRule := ReviewEvidence.rule shortScreen singleWithDistribution

theorem booklet_limits_and_dependency :
    let base := {singleWithDistribution with mutualFundGainsBox2a := 0}
    let dependent := {base with
      anyFilerClaimable := true, wagesSalariesAndTips := 5255, taxableInterestDividendsAndPensions := 15000}
    TaxableYear.legalBand (shortFacts singleWithDistribution) = true ∧
    TaxableYear.filingGuide (shortFacts singleWithDistribution) = false ∧
    TaxableYear.filingGuide (shortFacts base) = true ∧
    TaxableYear.filingGuide (shortFacts {base with outsideCaliforniaSource := true}) = false ∧
    TaxableYear.filingGuide (shortFacts dependent) = false ∧
    TaxableYear.filingGuide (shortFacts {dependent with wagesSalariesAndTips := 5256}) = true := by
  decide +kernel

-- Ordinary quarterly fee, non-EFT, with no grant of an extension.
-- §45151 uses the 25th. Resolve the two bases only when the arithmetic agrees.
def wasteQuarter (q : DelinquentReturn) : Option DelinquentReturn := do
  let d := q.periodEnds
  guard (d.valid && d.month % 3 == 0 && d == Procedure.monthEndAfter d 0 &&
    q.holidays.all Date.valid && q.asOf.valid && q.filed.all Date.valid &&
    q.amounts.all (fun p => p.paid.all Date.valid) &&
    portionAmount q.amounts + q.priorPrepaymentsOrInstallmentsCents == q.amountForPeriodCents)
  let due ← Returns.following {Procedure.months d 1 with day := 25} q.holidays
  return {q with paymentDue := due, filingDue := due}

-- The numerator is in tenths of one cent, so no rounding assumption
-- enters the comparison of the references to fee and surcharge.
def wastePenalty (q : DelinquentReturn) (base : Nat) : Option Nat := do
  let x ← wasteQuarter q
  guard (!x.remittingByEFT && x.filingProvision == "45151")
  let due ← latePaymentBasis "45153" "45201" x
  let filing := if missedOrdinaryReturn "45153" x then base else 0
  return min base (due + filing)

def wasteComparisons (q : DelinquentReturn) : Findings :=
  let due := (wasteQuarter q).map (·.filingDue)
  let literal := q.surchargeCents.bind (wastePenalty q)
  let fee := wastePenalty q q.amountForPeriodCents
  if q.remittingByEFT then [showIf true (.reference "RTC §45160(d)–(h).")] else
  [showDate due "Quarter-end, filing calendar and payment ledger.",
   showIf (due.isSome && (due != some q.filingDue || due != some q.paymentDue))
     (.reference "Ordinary deadline used. A later supplied date requires a grant under §45152 or §45152.5."),
   showIf literal.isSome (.units "§45153(b)–(c) surcharge base, penalty in tenths of a cent" (literal.getD 0)),
   showIf fee.isSome (.units "§45151 fee base, penalty in tenths of a cent" (fee.getD 0)),
   showIf (literal.isSome && fee == literal) (.ratio (Int.ofNat (fee.getD 0)) 1000),
   showIf (fee.isSome && literal.isSome && fee != literal)
     (.conflict "The period fee and supplied surcharge yield different penalty amounts."),
   showIf (literal.isNone || fee.isNone) (.missing "Fee and surcharge for this non-EFT §45151 return.")]

def quarterlyWaste := defaultLateExample "45153"
def penaltyRule := ReviewEvidence.rule wasteComparisons quarterlyWaste
theorem fee_and_surcharge_bases :
    (wasteQuarter quarterlyWaste).map (·.paymentDue) = some ⟨2025,4,25⟩ ∧
    wastePenalty quarterlyWaste 50000 = some 50000 ∧
    wastePenalty quarterlyWaste 30000 = some 30000 ∧
    wastePenalty {quarterlyWaste with filed := some ⟨2025,4,25⟩} 50000 = some 40000 ∧
    wastePenalty {quarterlyWaste with remittingByEFT := true} 50000 = none := by decide +kernel
end TaxLaw.ReviewProcedure
