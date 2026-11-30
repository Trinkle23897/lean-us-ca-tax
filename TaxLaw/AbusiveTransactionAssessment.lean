import TaxLaw.AmnestyApplications
import TaxLaw.InterestOnUnpaidPortions
import TaxLaw.FranchiseExaminationPowers
import TaxLaw.ContactAssessment
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure TransactionFindings where
  taxAvoidancePrincipalPurpose : Bool
  listed18407 : Bool
  indicators : AvoidanceIndicators
  deriving Repr, ToJson, FromJson
def stateAvoidance (post : Bool) (p : TransactionFindings) :=
  if post then avoidance19777 p.indicators else p.taxAvoidancePrincipalPurpose || p.listed18407
structure ExtendedAvoidancePeriod where
  returnUnderThisPart : Bool
  filed : Date
  ordinaryLimit : Date
  mailed : Date
  relatedToTransaction : Bool
  transaction : TransactionFindings
  limitationResJudicataOrOtherClosure20110801 : Bool
  deriving Repr, ToJson, FromJson
def assessmentFromAbuse (p : ExtendedAvoidancePeriod) : TaxableYear.Assessment :=
  let openYear := !p.limitationResJudicataOrOtherClosure20110801
  let post := p.mailed.stamp ≥ 20110801 && openYear
  let covered := p.returnUnderThisPart && p.relatedToTransaction && stateAvoidance post p.transaction
  ⟨p.filed,p.mailed,p.ordinaryLimit,covered,openYear⟩
def extendedLimitRows (src : String) (p : ExtendedAvoidancePeriod) : Plan Effect :=
  let a := assessmentFromAbuse p
  let applies := a.covered19755 && p.filed.valid && p.mailed.valid && p.ordinaryLimit.valid &&
    p.filed.year ≥ 2000 && p.filed.stamp ≤ p.mailed.stamp
  let years := TaxableYear.alternativeYears a
  let last := TaxableYear.outsideDate a
  let branch := fun n => [clause (applies && years == n) False (Effect.deadline last)]
  let blocked := p.mailed.stamp ≥ 20110801 && !a.notClosed20110801
  ⟨src,[branch 8,branch 12,
    directRow (applies && !blocked && p.mailed.stamp ≤ last.stamp) "Within the later of the applicable abusive-transaction period and Article 3 period." ++
    directRow blocked "Twelve-year provision cannot reopen a year closed as of August 1, 2011. Respect independent bars."]⟩
def listedArrangement : TransactionFindings := ⟨false,true,{listed6707A := true}⟩
def avoidanceAssessmentCase : ExtendedAvoidancePeriod :=
  ⟨true,⟨2006,4,15⟩,⟨2010,4,15⟩,⟨2011,8,1⟩,true,listedArrangement,false⟩
theorem eight_and_twelve_year_limits :
    let a := avoidanceAssessmentCase
    TaxableYear.outsideDate (assessmentFromAbuse a) = ⟨2018,4,15⟩ ∧
    TaxableYear.outsideDate (assessmentFromAbuse {a with mailed := ⟨2011,7,31⟩}) = ⟨2014,4,15⟩ ∧
    TaxableYear.outsideDate (assessmentFromAbuse {a with ordinaryLimit := ⟨2019,8,5⟩}) = ⟨2019,8,5⟩ :=
  by decide +kernel

-- Each debt concerns this transaction only. On a post-contact amendment
-- followed by an NPA, the NPA principal includes the amended tax.
structure PostContactAssessment where
  indicators : AvoidanceIndicators
  limitationOpenOn20110324 : Bool
  contactByFTBForThisTransaction : Option Date
  qualifyingVCIStatementMailedToLastAddress : Option Date
  amendedReportingTransaction : Option Date
  correctedTax : TaxPortion
  npaIssued19033 : Option Date
  npaMailed : Option Date
  npaAttributableTax : TaxPortion
  deriving Repr, ToJson, FromJson
def earliestContact (p : PostContactAssessment) : Option Date :=
  p.contactByFTBForThisTransaction.map (fun d => Procedure.earlier d p.qualifyingVCIStatementMailedToLastAddress)
    <|> p.qualifyingVCIStatementMailedToLastAddress
def correctionFromContact (p : PostContactAssessment) : TaxableYear.Correction :=
  let t := p.indicators
  ⟨⟨t.incomeOrFranchiseTaxShelter6662,t.reportable6707A,t.satisfies6664d3A,t.listed6707A,t.grossMisstatement6404g,t.subjectTo19774⟩,
    0,false,p.amendedReportingTransaction,none,earliestContact p,p.npaIssued19033,
    p.correctedTax.principalCents,p.npaAttributableTax.principalCents,0,0,0,false⟩
def contactPeriodReady (p : PostContactAssessment) :=
  let contact := earliestContact p
  p.limitationOpenOn20110324 && p.contactByFTBForThisTransaction.all Date.valid &&
    p.qualifyingVCIStatementMailedToLastAddress.all Date.valid &&
    (p.npaIssued19033.isSome == p.npaMailed.isSome) &&
    p.npaMailed.all (fun d => d.valid && d.stamp ≥ 20110324 && p.npaIssued19033.any
      (fun issued => issued.valid && issued.stamp ≤ d.stamp && contact.all (·.stamp ≤ d.stamp))) &&
    p.amendedReportingTransaction.all (fun d => d.valid && d.stamp > 20110622 &&
      contact != some d && p.npaIssued19033 != some d)
def correctionInterest (p : PostContactAssessment) (amended : Bool) : Option Nat := do
  guard (contactPeriodReady p)
  let q := correctionFromContact p
  let amount := if amended then TaxableYear.halfPortion q else TaxableYear.fullPortion q
  if amount == 0 then return 0
  let base := if amended then p.correctedTax else p.npaAttributableTax
  guard (base.kind == .incomeTax && [10,11].contains base.part)
  if amended then
    guard (paidByDate base.asOf p.amendedReportingTransaction && !unresolvedGrace base)
    dueInterestCents base
  else
    let day ← p.npaMailed
    guard (day.stamp ≥ (lastPaymentDay base).stamp)
    let proposed := {base with principalCents := amount, asOf := day, paid := none}
    guard (!unresolvedGrace proposed)
    dueInterestCents proposed
def contactPenaltyHalfCents (p : PostContactAssessment) : Option Nat := do
  let a ← correctionInterest p true
  let n ← correctionInterest p false
  return a + 2*n
def postContactRows (src : String) (p : PostContactAssessment) : Plan Effect :=
  let t := p.indicators
  let q := correctionFromContact p
  let valid := contactPeriodReady p
  let full := valid && TaxableYear.fullPortion q > 0
  let half := valid && TaxableYear.halfPortion q > 0
  let sum := contactPenaltyHalfCents p
  let row := directRow
  ⟨src,[
    row full "100 percent of section 19101 interest from the unextended last payment day through NPA mailing." ++
      [clause full False (.cents (TaxableYear.fullPortion q))],
    row (avoidance19777 t) "Abusive tax avoidance transaction within this section.",
    row t.incomeOrFranchiseTaxShelter6662 "IRC section 6662(d)(2)(C) shelter with state substitution.",
    row (t.reportable6707A && !t.satisfies6664d3A) "Reportable transaction lacking the section 6664(d)(3)(A) requirements.",
    row t.listed6707A "Listed transaction.",
    row t.grossMisstatement6404g "Gross misstatement.",
    row t.subjectTo19774 "Section 19774 transaction.",
    row (full || half) "Total additional penalty rounded once to cents." ++
      [clause ((full || half) && sum.isSome) False (.cents ((sum.getD 0 + 1)/2)),
       clause ((full || half) && sum.isNone) False (.review "Verify the separate bases, dates, suspensions and section 19101 interest.")],
    row half "After contact and before issuance, apply 50 percent of section 19101 interest to this amended principal." ++
      [clause half False (.cents (TaxableYear.halfPortion q))],
    row (half && p.npaIssued19033.isSome) "Only later NPA principal in excess of the amended amount bears the full rate.",
    row valid "Within the 2011 timing rule." ++
      [clause (!valid) False (.review "Check chronology, same-day order, open assessment period and law effective on each date.")]]⟩
def postContactCase : PostContactAssessment :=
  let tax := {shortIncomeArrear with paid := some ⟨2025,6,30⟩}
  ⟨listedArrangement.indicators,true,some ⟨2025,6,29⟩,none,some ⟨2025,6,30⟩,tax,
    some ⟨2025,7,1⟩,some ⟨2025,7,1⟩,{tax with principalCents := 73000, taxUnderpaymentForPeriodCents := 73000}⟩
theorem contact_excludes_double_charge :
    let p := postContactCase
    TaxableYear.fullPortion (correctionFromContact p) = 36500 ∧
    contactPenaltyHalfCents p = some 38 ∧
    contactPenaltyHalfCents {p with contactByFTBForThisTransaction := none} = some 0 ∧
    !contactPeriodReady {p with amendedReportingTransaction := some ⟨2011,6,22⟩} ∧
    California.Statute.plusDays 90 ⟨2011,3,24⟩ = ⟨2011,6,22⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
