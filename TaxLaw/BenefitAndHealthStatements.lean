import TaxLaw.MarketEntries
import TaxLaw.EventStatements
import TaxLaw.RedemptionPlan

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
namespace EmploymentCopy
deriving instance Repr,ToJson,FromJson for ReturnsData.Exercise
end EmploymentCopy
structure CoverageOfficer where
  provider : Bool
  largeEmployer : Bool
  offers : Bool
  requiredFullTimeCopy : Bool
  coveredMonths : List Nat := []
  monthlyOffer : List Nat := []
  waitingDays : Nat := 0
  monthlyPremium : Nat := 0
  employerBps : Nat := 0
  employeeShare : Nat := 0
  premiumCredit : Nat := 0
  individualQHP : Bool := false
  employerPlan : Bool := false
  smallGroupExchange : Bool := false
  missingTINAllowed : Bool := false
  government : Bool := false
  combinedReporting : Bool := false
  prominentAccessible : Bool := false
  posted : Option Date := none
  availableUntil : Option Date := none
  request : Option Date := none
  priorElectronic : Bool := false
  revokedWritten : Bool := false
  closed : List Date := []
  deriving Repr,ToJson,FromJson
def accessibleWebsite (x : CoverageOfficer) :=
  x.prominentAccessible && x.posted.any (fun d => d.valid && d.stamp ≤ 20260302) &&
    x.availableUntil.any (fun d => d.valid && d.stamp ≥ 20261015)
def consentCopies (x : CoverageOfficer) := x.priorElectronic && !x.revokedWritten
def coverageDelivery (provider : Bool) (x : CoverageOfficer) : Option Date := do
  guard (if provider then x.provider else x.largeEmployer && x.requiredFullTimeCopy)
  let n : ReturnsData.CoveredNotices :=
    ⟨2025,x.provider,x.largeEmployer,accessibleWebsite x,x.request,⟨2026,3,2⟩⟩
  let due ← ReturnsData.noticeOwed n
  Returns.following due x.closed
def requestedHealth : CoverageOfficer :=
  {provider := true,largeEmployer := true,offers := true,requiredFullTimeCopy := true,
   prominentAccessible := true,posted := some ⟨2026,2,28⟩,availableUntil := some ⟨2026,10,15⟩,
   request := some ⟨2026,9,20⟩}
structure RetirementReports where
  yearEnd : Date := ⟨2025,12,31⟩
  applies203 : Bool := false
  multipleEmployers : Bool := false
  includedByReg : Bool := false
  separated : Bool := false
  vestedDeferred : Bool := false
  unpaidAllYear : Bool := false
  reportYearConfirmed : Bool := false
  extension : Option Date := none
  single403 : Bool := false
  deferredPlan : Bool := false
  ownerTrust : Bool := false
  ownerContract : Bool := false
  iraRegulation : Bool := false
  distributions : Bool := false
  esop : Bool := false
  designatedRoth : Bool := false
  overlap6050Y : Bool := false
  changed : Bool := false
  employerSelf : Bool := false
  merger : Option Date := none
  ira : Bool := false
  tax4973 : Bool := false
  tax4974 : Bool := false
  otherActivityOrRollover : Bool := false
  definedBenefit412 : Bool := false
  planYearsPrior412 : Nat := 0
  additionalReport : Bool := false
  contribution : Nat := 0
  closed : List Date := []
  deriving Repr,ToJson,FromJson
def planInformation (x : RetirementReports) :=
  !x.overlap6050Y && (x.ownerTrust || x.ownerContract || x.iraRegulation ||
    x.distributions || x.esop || x.designatedRoth)
def vestingReport (x : RetirementReports) :=
  x.applies203 && (!x.multipleEmployers || x.includedByReg)
def beneficiaryNotice (x : RetirementReports) :=
  vestingReport x && x.separated && x.vestedDeferred && x.unpaidAllYear && x.reportYearConfirmed
def annualSSA (x : RetirementReports) :=
  let endOfMonth := Procedure.monthEndAfter x.yearEnd 7
  Returns.following (Remedy.laterDate endOfMonth (x.extension.getD endOfMonth)) x.closed
def exemptIRAannual (x : RetirementReports) :=
  x.ira && !x.tax4973 && !x.tax4974 && !x.otherActivityOrRollover
def annualPlan (x : RetirementReports) := (x.deferredPlan || x.ira) && !exemptIRAannual x
def minimumLead (d : Date) (days : Nat) :=
  (List.range days).foldl (fun v _ => OwnerRedemption.dayBefore v) d
def valuationDue (x : RetirementReports) :=
  if x.deferredPlan then x.merger.map (fun d => minimumLead d 30) else none
def certifierDue (x : RetirementReports) :=
  x.definedBenefit412 && (x.planYearsPrior412%3 == 0 || x.additionalReport)
def vestingWorkers : RetirementReports :=
  {applies203 := true,deferredPlan := true,separated := true,vestedDeferred := true,
   unpaidAllYear := true,reportYearConfirmed := true,merger := some ⟨2025,9,15⟩,
   distributions := true,definedBenefit412 := true,planYearsPrior412 := 3,contribution := 17500}
structure FringeData where
  planSection : Nat
  employees : Nat
  eligible : Nat
  participating : Nat
  highlyPaid : Nat
  cost : Nat
  multiemployer : Bool
  additional : Bool
  deriving Repr, ToJson, FromJson

structure EmployeePolicies where
  policies : Nat
  employees : Nat
  insured : Nat
  withoutConsent : Nat
  valueAtYearEnd : Nat
  applicableOwner : Bool
  deriving Repr, ToJson, FromJson

structure EmployeeStockCopy where
  transfer : ReturnsData.Exercise
  treatedAsOption : Bool
  ftb : Bool
  closed : List Date
  deriving Repr, ToJson, FromJson

def specifiedFringe (x : FringeData) :=
  [79,105,106,125,127,129,137].contains x.planSection
def policyRecord (x : EmployeePolicies) := x.applicableOwner && x.policies > 0
inductive WorkNotice where
  | share (information copy ftb : Bool) (byDate : Option Date)
  | health (information requestMode eDelivery : Bool) (byDate : Option Date)
  | fringe (record information : Bool) (cost : Nat)
  | insured (report : Bool) (lacking totalValue : Nat)
  | agriculture (report : Bool) (gain : Nat)
  | plan (information change : Bool) (copyOrValuation : Option Date) (fixed : Option Nat)
  deriving Repr,DecidableEq,ToJson
def transferStatementValue (x : EmployeeStockCopy) : WorkNotice :=
  let f := x.transfer
  let report := ReturnsData.optionCopy f
  .share report report (stateCopy "6039" report false false false x.ftb)
    (if report then annualStatements f.year x.closed else none)

def pensionReportsValue (x : RetirementReports) : WorkNotice :=
  .plan (planInformation x) false none none

def healthSupplyNoticeValue (x : CoverageOfficer) : WorkNotice :=
  .health x.provider (x.provider && accessibleWebsite x) (consentCopies x) (coverageDelivery true x)

def largeHealthNoticeValue (x : CoverageOfficer) : WorkNotice :=
  .health x.largeEmployer (x.largeEmployer && accessibleWebsite x) (consentCopies x) (coverageDelivery false x)

def separatedVestingValue (x : RetirementReports) : WorkNotice :=
  .plan (vestingReport x) (vestingReport x && x.changed)
    (if beneficiaryNotice x then annualSSA x else none) none

def pensionMergerTimeValue (x : RetirementReports) : WorkNotice :=
  .plan (annualPlan x) x.merger.isSome (valuationDue x) none

def planValuationValue (x : RetirementReports) : WorkNotice :=
  .plan (certifierDue x) false none (if certifierDue x then some x.contribution else none)

def fringeReportValue (x : FringeData) : WorkNotice :=
  .fringe (specifiedFringe x) false x.cost

def insuredWorkforceValue (x : EmployeePolicies) : WorkNotice :=
  .insured (policyRecord x) x.withoutConsent x.valueAtYearEnd

def marketRepaymentValue (x : Nat) : WorkNotice :=
  .agriculture (x > 0) x

theorem requested_copy_due :
    coverageDelivery false requestedHealth = some ⟨2026,10,20⟩ := by decide +kernel
theorem rollover_activates_year :
    exemptIRAannual {ira := true} ∧ !exemptIRAannual {ira := true,otherActivityOrRollover := true} := by decide +kernel
def transferStatementRows (x : EmployeeStockCopy) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := x.transfer
  let applies := ReturnsData.optionCopy a

  [[ok applies],
   [ok a.transferOnISOExercise],
   [ok a.recordedLegalTransferQualified423c],
   [ok applies],
   [day (if applies then annualStatements a.year x.closed else none)],
   [ok applies],
   [ok x.treatedAsOption],
   [ok (a.recordedLegalTransferQualified423c && a.firstByExerciser)],
   [ok a.recordedLegalTransferQualified423c],
   [traceIf applies "Consult §§422 and 423"],
   [ok a.transferOnISOExercise],
   [ok a.recordedLegalTransferQualified423c]]

def pensionReportsRows (x : RetirementReports) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  List.flatten
    [[[ok (x.ownerTrust || x.ownerContract)],
      [ok (x.ownerTrust || x.ownerContract)],
      [ok x.ownerTrust],
      [ok x.ownerContract],
      [ok (x.ownerTrust || x.ownerContract)],
      [ok x.iraRegulation]],
     List.replicate 5 [ok (x.distributions && !x.overlap6050Y)],
     List.replicate 4 [ok x.esop],
     [[ok x.designatedRoth],
      [ok x.overlap6050Y],
      [traceIf true "§§6652(e),6721,6722"],
      [traceIf true "§7207"],
      [traceIf true "§6704"],
      [traceIf true "§6050Y"]]]

def healthSupplyNoticeRows (x : CoverageOfficer) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := x.provider
  let due := coverageDelivery true x

  List.flatten
    [List.replicate 5 [ok a],
     [[countIf a x.coveredMonths.eraseDups.length],
      [ok x.individualQHP],
      [ok x.individualQHP],
      [val x.individualQHP x.premiumCredit],
      [ok a],
      [ok x.missingTINAllowed],
      [ok x.employerPlan],
      [ok x.employerPlan],
      [val x.employerPlan x.employeeShare],
      [ok x.smallGroupExchange]],
     List.replicate 3 [day due],
     [[dateIf a ⟨2026,1,31⟩],
      [ok (a && accessibleWebsite x)],
      [ok (a && accessibleWebsite x)],
      [day due],
      [dateIf (a && accessibleWebsite x) ⟨2026,1,31⟩],
      [day (x.request.map (California.Statute.plusDays 30))],
      [ok (consentCopies x)],
      [ok x.government],
      [ok a]]]

def largeHealthNoticeRows (x : CoverageOfficer) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := x.largeEmployer
  let due := coverageDelivery false x

  List.flatten
    [List.replicate 5 [ok a],
     [[ok x.offers],
      [ok x.offers],
      [countIf x.offers x.waitingDays],
      [countIf x.offers x.monthlyOffer.eraseDups.length],
      [val x.offers x.monthlyPremium],
      [countIf x.offers x.employerBps],
      [ok x.requiredFullTimeCopy],
      [ok x.requiredFullTimeCopy],
      [ok a],
      [ok a]],
     List.replicate 3 [day due],
     [[dateIf a ⟨2026,1,31⟩],
      [ok (a && accessibleWebsite x)],
      [ok (a && accessibleWebsite x)],
      [day due],
      [dateIf (a && accessibleWebsite x) ⟨2026,1,31⟩],
      [day (x.request.map (California.Statute.plusDays 30))],
      [ok (consentCopies x)]],
     List.replicate 3 [ok x.combinedReporting],
     [[ok x.government],
      [ok a]]]

def separatedVestingRows (x : RetirementReports) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let r := vestingReport x

  List.flatten
    [List.replicate 4 [ok r],
     [[ok (beneficiaryNotice x)],
      [ok x.separated],
      [ok x.vestedDeferred],
      [ok x.unpaidAllYear]],
     List.replicate 3 [ok (beneficiaryNotice x)],
     List.replicate 5 [ok (r && x.changed)],
     [[traceIf x.separated "Voluntary information under applicable regulations"],
      [ok r],
      [traceIf x.separated "Voluntary information under applicable regulations"],
      [traceIf x.separated "Voluntary information under applicable regulations"],
      [ok r],
      [day (if beneficiaryNotice x then annualSSA x else none)],
      [checkIf r "Review plan filings"],
      [ok (x.multipleEmployers && x.includedByReg)],
      [ok x.single403],
      [traceIf true "§6652"]]]

def pensionMergerTimeRows (x : RetirementReports) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  List.flatten
    [[[ok (annualPlan x)],
      [day (valuationDue x)],
      [ok x.employerSelf],
      [ok (exemptIRAannual x)],
      [ok (!x.tax4973 && !x.tax4974)]],
     List.replicate 3 [ok (!x.otherActivityOrRollover)],
     [[ok (x.tax4973 || x.tax4974)],
      [ok x.tax4973],
      [ok x.tax4974],
      [ok x.single403],
      [traceIf true "§6652"]]]

def planValuationRows (x : RetirementReports) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  List.flatten
    [List.replicate 3 [ok (certifierDue x)],
     [[val (certifierDue x) x.contribution]],
     List.replicate 6 [ok (certifierDue x)],
     [[traceIf true "ERISA coordination"]]]

def fringeReportRows (x : FringeData) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let f := specifiedFringe x

  List.flatten
    [[[traceIf f "Filing suspended under Notice 2002-24"],
      [countIf f x.employees],
      [countIf f x.eligible],
      [countIf f x.participating],
      [val f x.cost],
      [ok f],
      [countIf f x.highlyPaid],
      [ok f]],
     List.replicate 4 [checkIf (f && x.additional) "Review specifically required return"],
     List.replicate 3 [countIf f x.planSection],
     [[ok (f && x.multiemployer)]]]

def insuredWorkforceRows (x : EmployeePolicies) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let a := policyRecord x

  [[ok a],
   [countIf a x.employees],
   [countIf a x.insured],
   [val a x.valueAtYearEnd],
   [ok a],
   [countIf a x.withoutConsent],
   [ok a],
   [ok a]]

def marketRepaymentRows (x : Nat) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val (x > 0) x],
   [val (x > 0) x]]

inductive EmployerFilingsQuestion where
  | transferStatement (facts : EmployeeStockCopy)
  | pensionReports (facts : RetirementReports)
  | healthSupplyNotice (facts : CoverageOfficer)
  | largeHealthNotice (facts : CoverageOfficer)
  | separatedVesting (facts : RetirementReports)
  | pensionMergerTime (facts : RetirementReports)
  | planValuation (facts : RetirementReports)
  | fringeReport (facts : FringeData)
  | insuredWorkforce (facts : EmployeePolicies)
  | marketRepayment (facts : Nat)
  deriving Repr, ToJson, FromJson

def employerFilingsPlan : EmployerFilingsQuestion → Plan TradeEffect
  | .transferStatement x => ⟨"US:6039",transferStatementRows x⟩
  | .pensionReports x => ⟨"US:6047",pensionReportsRows x⟩
  | .healthSupplyNotice x => ⟨"US:6055",healthSupplyNoticeRows x⟩
  | .largeHealthNotice x => ⟨"US:6056",largeHealthNoticeRows x⟩
  | .separatedVesting x => ⟨"US:6057",separatedVestingRows x⟩
  | .pensionMergerTime x => ⟨"US:6058",pensionMergerTimeRows x⟩
  | .planValuation x => ⟨"US:6059",planValuationRows x⟩
  | .fringeReport x => ⟨"US:6039D",fringeReportRows x⟩
  | .insuredWorkforce x => ⟨"US:6039I",insuredWorkforceRows x⟩
  | .marketRepayment x => ⟨"US:6039J",marketRepaymentRows x⟩

abbrev employerFilingsRule := readPlan employerFilingsPlan
theorem employerFilings_cases (k : String) (x : EmployerFilingsQuestion) (v : Judgments TradeEffect) :
    resolve (employerFilingsRule k) x = some v ↔ permits (employerFilingsRule k) x v :=
  prescribed_effect _ _ _

def employerFilingsAnswer (x : EmployerFilingsQuestion) :=
  some (match x with
    | .transferStatement q => transferStatementValue q
    | .pensionReports q => pensionReportsValue q
    | .healthSupplyNotice q => healthSupplyNoticeValue q
    | .largeHealthNotice q => largeHealthNoticeValue q
    | .separatedVesting q => separatedVestingValue q
    | .pensionMergerTime q => pensionMergerTimeValue q
    | .planValuation q => planValuationValue q
    | .fringeReport q => fringeReportValue q
    | .insuredWorkforce q => insuredWorkforceValue q
    | .marketRepayment q => marketRepaymentValue q)

def employerFilingsCalcRule (k : String) (x : EmployerFilingsQuestion) : Option (Resolution WorkNotice) := do
  let ok : Bool := match x with
    | .transferStatement _ => k == "US:6039"
    | .pensionReports _ => k == "US:6047"
    | .healthSupplyNotice _ => k == "US:6055"
    | .largeHealthNotice _ => k == "US:6056"
    | .separatedVesting _ => k == "US:6057"
    | .pensionMergerTime _ => k == "US:6058"
    | .planValuation _ => k == "US:6059"
    | .fringeReport _ => k == "US:6039D"
    | .insuredWorkforce _ => k == "US:6039I"
    | .marketRepayment _ => k == "US:6039J"
  guard ok
  let r ← employerFilingsAnswer x
  return .onlyWhen true r r

theorem employerFilingsCalc_exact (k : String) (x : EmployerFilingsQuestion) (r : WorkNotice) :
    resolve (employerFilingsCalcRule k) x = some r ↔ permits (employerFilingsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
