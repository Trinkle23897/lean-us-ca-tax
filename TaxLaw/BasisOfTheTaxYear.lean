import TaxLaw.PersonalDeferralAndMethods
import TaxLaw.DaysOfChange

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

inductive RateReferral where
  | alienIndividual | affectedForeignJurisdiction | nonresidentWithholding | minimum
  | deathRelief | restoredClaimOfRight | exemptCorporationBusiness | accumulated
  | personalHolding | foreignCorporateWithholding
  deriving Repr,ToJson,FromJson,DecidableEq

def individualReferral (k : RateReferral) : List EstimateLine :=
  [taxLine (k==.alienIndividual) "US:871",taxLine (k==.affectedForeignJurisdiction) "US:891",
   taxLine (k==.nonresidentWithholding) "US:1441",taxLine (k==.minimum) "US:55",
   taxLine (k==.deathRelief) "US:692",taxLine (k==.restoredClaimOfRight) "US:1341"]

def corporateReferral (k : RateReferral) : List EstimateLine :=
  [taxLine (k==.exemptCorporationBusiness) "US:511",
   taxLine (k==.accumulated) "US:531" ++ taxLine (k==.personalHolding) "US:541",
   taxLine (k==.affectedForeignJurisdiction) "US:891",taxLine (k==.foreignCorporateWithholding) "US:1442",
   taxLine (k==.minimum) "US:55"]

def adjustedHighest (x : AccountingYear.RateChange) : List EstimateLine :=
  let question := EnterpriseLaw.usSplit x
  let on := question.join.isSome
  let p := AccountingYear.tax x
  let v := p.liability
  let rate := p.highestReference.getD ⟨0,1⟩
  let repeal := on && x.repealed
  let after := x.kind==.beginningAfter || x.kind==.endingAfter
  [taxLine on "Intervening change after opening day" ++ missingEstimate question.isNone "Check taxable dates",
   baseLine on x.oldFull ++ baseLine on (if x.repealed then 0 else x.newFull),
   [clause on False (.fractionalDollars v.numerator (v.beforeDays+v.onOrAfterDays))] ++ baseLine on v.weightedTax,
   taxLine repeal "Apply repeal rules",taxLine repeal "Repeal changes rate",baseLine repeal 0,
   quarterDate question.isSome p.changeDay,quarterDate (question.isSome && after) p.changeDay,
   quarterDate (question.isSome && x.kind==.beginningOnOrAfter) p.changeDay,
   taxLine (x.exclusion==.section1f) "No inflation blend",
   [clause (on && p.highestReference.isSome) False (.rate rate.numeratorPPM (1000000*rate.denominator))],
   taxLine (x.exclusion==.section1i) "No blend under 1(i)"]

inductive YearBasis441 where
  | accounts (data : Accounts.Period)
  | reference (day : AccountingYear.Reference) (daysOnApprovedWeekSwitch : Option Nat)
  | votingGroup (data : AccountingYear.Export)
  | services (data : AccountingYear.PSC)
  deriving Repr,ToJson,FromJson

def closingBasis (k : YearBasis441) : Option Accounts.Year :=
  match k with
  | .accounts a => some (AccountingYear.forFederal a)
  | .reference r _ =>
      if (AccountingYear.dates {r with companyCA := false}).toOption.isSome then
        some (.weeks r.election.month r.election.weekday r.election.nearest) else none
  | .votingGroup a => (AccountingYear.disc a).toOption.map (·.year)
  | .services p => (AccountingYear.services p).toOption.map (·.basis)

def closing441 (k : YearBasis441) : List EstimateLine :=
  let r := closingBasis k
  let value := r.getD .calendar
  let annual := r.any Accounts.eligibleAnnual
  let plain := match k with | .accounts p => some p | _ => none
  let week := match value with | .weeks _ d n => some (d,n) | _ => none
  let selection := match k with | .reference q n => some (q,n) | _ => none
  let dates := selection.bind fun p => (AccountingYear.dates {p.1 with companyCA := false}).toOption
  let shift := selection.bind (·.2)
  let special := dates.any (·.nominalMonthUsed)
  let d := (dates.map (·.intervalForTest)).getD ⟨⟨1,1,1⟩,⟨1,12,31⟩⟩
  let days := shift.getD 0
  let change := dates.isSome && shift.isSome && 0<days && days<371
  let short := match value with | .short a b => some (a,b) | _ => none
  let ends := short.getD (⟨1,1,1⟩,⟨1,12,31⟩)
  let close := fun (x : Bool) => numbers (annual && x) (AccountingYear.month value)
  let disc := match k with | .votingGroup _ => true | _ => false
  [close true ++ missingEstimate r.isNone "Establish year, election and appropriate evidence",
   taxLine r.isSome "Apply taxable year definitions",
   close (plain.any (·.regularBooks)),close (r==some .calendar),
   quarterDate short.isSome ends.1 ++ quarterDate short.isSome ends.2,close disc,
   close (plain.any (·.regularBooks)),numbers (r==some .calendar) 12,
   close (value != .calendar),numbers week.isSome (week.getD (0,false)).1,
   taxLine (week.any fun w => !w.2) "Last occurrence in month",
   taxLine (week.any (·.2)) "Nearest to month end",numbers dates.isSome ((dates.map (·.actualDays)).getD 0),
   taxLine special "Use nominal month for applicability, preserving actual days under section 15",
   quarterDate special d.first,quarterDate special d.last,
   quarterDate (dates.isSome && !special) d.first ++ quarterDate (dates.isSome && !special) d.last,
   numbers change days,taxLine (change && (days<7 || days≥359)) "Do not annualize",
   taxLine (change && days<7) "Append to next year",
   [clause (change && days≥7 && days<359) False (.rate days 365)],
   taxLine week.isSome "Secretary may set entity terms",taxLine true "Secretary shall prescribe implementation"]

def specifiedYear441 (k : YearBasis441) : List EstimateLine :=
  let p := match k with | .accounts a => some a | _ => none
  let ordinary := p.any fun x => (AccountingYear.forFederal x)==.calendar && x.shortReturn.isNone
  let votes := match k with | .votingGroup a => some a | _ => none
  let v := votes.bind fun q => (AccountingYear.disc q).toOption
  let groupVotes := v.bind (·.selectedVotes)
  let tied := votes.any fun q => q.holders.any fun h =>
    h.period != q.chosen && AccountingYear.topPeriod q.holders h.period
  let services := match k with | .services a => some a | _ => none
  let s := services.bind fun a => (AccountingYear.services a).toOption
  let psc := s.any (·.personalServiceCorp)
  [taxLine ordinary "Calendar year fallback",
   numbers (ordinary && p.any fun a => !a.regularBooks) 12,
   numbers (ordinary && p.any fun a => !Accounts.eligibleAnnual a.regular) 12,
   numbers (ordinary && p.any fun a => !Accounts.eligibleAnnual a.regular && a.regularBooks) 12,
   numbers v.isSome ((v.map fun q => AccountingYear.month q.year).getD 0),
   numbers (tied && groupVotes.isSome) (groupVotes.getD 0),
   taxLine (v.any fun q => !q.reconsidered) "No qualifying substantial ownership change",
   numbers groupVotes.isSome (groupVotes.getD 0),
   numbers psc ((s.map fun a => AccountingYear.month a.basis).getD 0),
   taxLine s.isSome "Apply modified personal service test",taxLine s.isSome "Any employee-owned share",
   taxLine s.isSome "Any interest for attribution from corporation",
   taxLine psc "Employee-owners exceed ten percent on group test"]

def annualAccountingPeriod (k : YearBasis441) := closing441 k ++ specifiedYear441 k

theorem accounting_tie_and_group :
    closingBasis (.votingGroup (AccountingYear.exporters true true)) = some (.fiscal 3) ∧
    closingBasis (.votingGroup (AccountingYear.exporters false true)) = some .calendar ∧
    closingBasis (.services (AccountingYear.startUp 10)) = some (.fiscal 3) ∧
    closingBasis (.services (AccountingYear.startUp 11)) = some .calendar := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
