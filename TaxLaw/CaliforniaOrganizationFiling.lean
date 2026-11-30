import TaxLaw.OrganizationDisclosures

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open California (Date)

def lateParts (due atDay : Date) :=
  if atDay.stamp ≤ due.stamp then 0 else
    12*atDay.year+atDay.month-(12*due.year+due.month) + (if atDay.day > due.day then 1 else 0)

structure FilingCharge where
  organizationDollars : Nat
  personalTotalDollars : Nat
  personallyJointAndSeveral : Bool
  deriving Repr, ToJson, DecidableEq

def lateNonprofit (s : ExemptReports) : Option FilingCharge := do
  if !mustReturn (stateDuty s.entity) then return ⟨0,0,false⟩
  let c := s.caCure
  let ordinary ← annualDue s.year 5
  let d := c.extendedDue.getD ordinary
  guard (d.valid && d.stamp ≥ ordinary.stamp && c.filedOrAsOf.valid &&
    c.writtenPersonalDue.all (fun p => p.valid && p.stamp ≥ d.stamp))
  let lateMonths := lateParts d c.filedOrAsOf
  let entityTax := if c.reasonableCause then 0 else min 40 (5*lateMonths)
  let afterDemand := (c.writtenPersonalDue.map fun day => lateParts day c.filedOrAsOf).getD 0
  let personal := if s.entity.foundation23709 && lateMonths > 0 && c.responsiblePersons > 0 && !c.personalReasonableCause
    then min 25 (5*afterDemand) else 0
  return ⟨entityTax,personal,personal > 0 && c.responsiblePersons > 1⟩

theorem notice_only_no_penalty (s : ExemptReports) (h : stateDuty s.entity = .postcardOrAnnual) :
    lateNonprofit s = some ⟨0,0,false⟩ := by simp [lateNonprofit,h,mustReturn]

def annualCaliforniaLines (s : ExemptReports) : List EstimateLine :=
  let x := s.entity
  let h := s.activities
  let d := stateDuty x
  let a := caPotential x
  let annual := mustReturn d
  let charity := annual && x.caKind == .code23701d
  let card := d == .postcardOrAnnual && s.year.start.year ≥ 2010
  let due := annualDue s.year 5
  let expense := lateNonprofit s
  let charge := expense.getD ⟨0,0,false⟩
  [taxLine a "Apply part 11 exempt organization reporting.",
   quarterDate (annual && due.isSome) (due.getD s.year.finish) ++
    taxLine annual "File gross income, receipts, disbursements and prescribed information. Keep the records.",
   taxLine (a && !annual) "Excepted from the ordinary annual return.",
   taxLine (a && (religiousRelief x || caSmall x)) "Mandatory exception.",
   taxLine (a && x.churchOrIntegratedAuxiliaryOrConvention) "Church, auxiliary or convention.",
   taxLine (a && caSmall x) "Normal gross receipts within the $50,000 threshold.",
   taxLine (a && x.exclusivelyReligiousOrder) "Exclusively religious order activities.",
   taxLine (a && x.ftbAccommodation != .none) "Apply the permitted simplified return, free statement or group filing."] ++
  operatingDisclosures charity h.election23704 ++
  [taxLine charity "Qualified disaster relief activities.",
   taxLine charity "Other information prescribed by FTB."] ++
  controlDisclosures (annual && h.controlling512) ++
  [taxLine card "Small-receipts electronic notice or annual return.",
   taxLine card "Furnish names, addresses, identification, principal officer and basis for continuing exemption.",
   taxLine (card && h.dissolved) "Notify FTB upon termination.",
   taxLine (s.year.start.year≥2010) "Notice period in scope."] ++
  revocationLines (stateStanding s) ++
  [taxLine (s.year.start.year≥2010) "Three-year rule in scope.",
   taxLine annual "Check the two distinct late-filing charges.",
   baseLine (expense.isSome && annual) charge.organizationDollars ++
    missingEstimate (annual && expense.isNone) "Review extensions, dates and written demands.",
   baseLine (expense.isSome && annual && x.foundation23709) charge.personalTotalDollars ++
    taxLine charge.personallyJointAndSeveral "Persons with a duty are jointly and severally liable for this single amount.",
   taxLine card "No subdivision (c) penalty on the electronic notice.",
   taxLine (s.year.start.year≥2012) "Apply the 2012 amendments.",
   taxLine (s.year.start.year≥2021) "Apply the amendments operative in 2021."]

inductive CorporatePlace where
  | domestic | foreignInState | unincorporated
  deriving Repr, DecidableEq, ToJson, FromJson
inductive RevocationOrigin where
  | under23703 | filingOrPayment | records19504 | impermissibleActivity | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure StateExemptRemedies where
  entity : ExemptEntity
  year : ReportPeriod
  asOf : Date
  unrelatedBusinessReturnRequired : Bool
  tax23731Cents : Nat
  requested23774 : Bool
  religiousOrganization : Bool
  place : CorporatePlace
  default23772or23774or23703ByTwelfthMonth : Bool
  chapterReturnOrTaxPart11or10_2DefaultByTwelfthMonth : Bool
  failed19504 : Bool
  impermissibleActivities : Bool
  suspended23775 : Bool
  suspended23301or5 : Bool
  compliance23305a : Bool
  requestedRevivor : Bool
  newApplicationRequired : Bool
  newApplicationFiled : Bool
  defaultsCausingActionMadeGood : Bool
  allActiveYearsInSuspensionFiledAndPaid : Bool
  priorRevocation : Option RevocationOrigin
  proofActivitiesCorrected : Bool
  proofFutureExemptActivity : Bool
  taxForNonexemptPeriodsPaid : Bool
  deriving Repr, ToJson, FromJson

def relatedAnnual (x : StateExemptRemedies) : List EstimateLine :=
  let early := x.entity.caKind == .education23712
  let d := annualDue x.year (if early then 4 else 5)
  let a := x.unrelatedBusinessReturnRequired
  [taxLine a "Executive officer verifies unrelated business return under penalty of perjury." ++
    installmentLine a x.tax23731Cents ++ quarterDate (a && !early && d.isSome) (d.getD x.year.finish),
   quarterDate (a && early && d.isSome) (d.getD x.year.finish)]
def exemptStatement (x : StateExemptRemedies) : List EstimateLine :=
  let relieved := caPotential x.entity && !mustReturn (stateDuty x.entity)
  let required := relieved && x.requested23774
  let d := annualDue x.year 5
  [taxLine required "Give name, address, activities, income sources and federal exemption section." ++
   taxLine (relieved && !religiousRelief x.entity) "FTB may also require gross receipts and assets." ++
   quarterDate (required && d.isSome) (d.getD x.year.finish),
   taxLine (required && x.religiousOrganization) "May use a notarized statement on letterhead solely to verify absence of unrelated business income." ++
   quarterDate (required && x.religiousOrganization && d.isSome) (d.getD x.year.finish)]

def pastCutoff (x : StateExemptRemedies) :=
  x.year.finish.valid && x.asOf.valid && x.asOf.stamp > (defaultCutoff x.year).stamp
def suspendEligible (x : StateExemptRemedies) :=
  x.entity.caKind != .outside && pastCutoff x && x.default23772or23774or23703ByTwelfthMonth &&
    x.place != .unincorporated
def suspensionRuleLines (x : StateExemptRemedies) : List EstimateLine :=
  let mayAct := suspendEligible x
  [quarterDate x.year.finish.valid (defaultCutoff x.year) ++
   taxLine (mayAct && x.place == .domestic) "Corporate powers, rights and privileges may be suspended." ++
   taxLine (mayAct && x.place == .foreignInState) "Exercise of corporate powers in California may be forfeited." ++
   taxLine mayAct "Retain the power to amend the articles to set forth a new name."]

def restoreCorporate (x : StateExemptRemedies) :=
  x.suspended23775 && x.compliance23305a && x.requestedRevivor &&
    (!x.newApplicationRequired || x.newApplicationFiled) && x.defaultsCausingActionMadeGood &&
    x.allActiveYearsInSuspensionFiledAndPaid
def reliefRuleLines (x : StateExemptRemedies) : List EstimateLine :=
  let a := x.suspended23775
  [taxLine (restoreCorporate x) "May be relieved of §23775 suspension or forfeiture.",
   taxLine a "Apply for revivor.",
   taxLine (a && x.newApplicationRequired) "File a new exemption application.",
   taxLine a "Cure outstanding submissions and balances causing suspension or forfeiture.",
   taxLine a "Submit forms and amounts for each affected active or asset-receiving year or part.",
   taxLine x.suspended23301or5 "A new exemption application may be required for §23305 revivor."]

def revocationDefault (x : StateExemptRemedies) :=
  pastCutoff x && x.chapterReturnOrTaxPart11or10_2DefaultByTwelfthMonth
def agencyMayRevoke (x : StateExemptRemedies) :=
  x.entity.caKind != .outside && (revocationDefault x || x.failed19504 || x.impermissibleActivities)
def revokeRuleLines (x : StateExemptRemedies) : List EstimateLine :=
  [taxLine (agencyMayRevoke x) "FTB may revoke exemption.",
   quarterDate (revocationDefault x) (defaultCutoff x.year),
   taxLine x.failed19504 "Failed examination or subpoena compliance.",
   taxLine x.impermissibleActivities "Activities exceed the exemption."]

def activityRevocation (x : StateExemptRemedies) := x.priorRevocation == some .impermissibleActivity
def mayReestablish (x : StateExemptRemedies) :=
  x.priorRevocation.any (· != .other) && x.newApplicationFiled && x.defaultsCausingActionMadeGood &&
    (!activityRevocation x || (x.proofActivitiesCorrected && x.proofFutureExemptActivity && x.taxForNonexemptPeriodsPaid))
def reinstateRuleLines (x : StateExemptRemedies) : List EstimateLine :=
  let a := x.priorRevocation.any (· != .other)
  let needProof := activityRevocation x
  [taxLine (mayReestablish x) "Exemption may be reestablished.",
   taxLine a "Require application and cure of the defaults.",
   taxLine (a && x.newApplicationFiled) "New exemption application filed.",
   taxLine (a && x.defaultsCausingActionMadeGood) "Missing submissions and amounts made good.",
   taxLine needProof "Require three additional showings.",
   taxLine (needProof && x.proofActivitiesCorrected) "Nonexempt conduct corrected.",
   taxLine (needProof && x.proofFutureExemptActivity) "Future exempt operation established.",
   taxLine (needProof && x.taxForNonexemptPeriodsPaid) "Tax paid for nonexempt periods."]

end TaxLaw.IncomeDeductionsLaw
