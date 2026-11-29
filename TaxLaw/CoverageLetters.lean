import TaxLaw.FamilyCoverage
namespace TaxLaw.Mandated
open SourceReading Procedure Merchants Lean
inductive Filer where
  | carrier | employerSponsor | department | exchange
  deriving Repr,DecidableEq,ToJson,FromJson
structure ReportFacts where
  responsible : Filer
  caPeopleProvidedMEC : Nat
  carrierFiledForEmployer : Bool
  equivalentWrittenStatementUnder2017VersionSupplied : Bool
  failedStateAgencyFilingAfterAutomaticExtensionAndHolidayRules : Bool
  us : ReturnsData.CoveredNotices
  reviewed2017StateBaselineAndCurrentExceptions : Bool
  deriving Repr,ToJson,FromJson
def mustCA (q : ReportFacts) :=
  q.caPeopleProvidedMEC>0 && !(q.responsible==.employerSponsor && q.carrierFiledForEmployer)
def mayPenalize (q : ReportFacts) :=
  mustCA q && (q.responsible==.employerSponsor || q.responsible==.carrier) &&
   q.failedStateAgencyFilingAfterAutomaticExtensionAndHolidayRules
structure Notices where
  federalMustReport : Bool
  usStatementDateHere : Option Date
  caMustReport : Bool
  caStillMustProvideWrittenStatement : Bool
  caNominalStatementBy : Option Date
  caNominalAgencyBy : Option Date
  caFTBAutomaticExtensionTo : Option Date
  caPotentialAgencyFilingPenalty : Nat
  deriving Repr,DecidableEq,ToJson
def dates (q : ReportFacts) : Notices :=
  let federal := q.us.providerOfEssential || q.us.subjectLargeEmployer
  let required := mustCA q
  let needed := required && !q.equivalentWrittenStatementUnder2017VersionSupplied
  let y := q.us.year
  ⟨federal,if federal then ReturnsData.noticeOwed q.us else none,required,needed,
    if needed then some (ReturnsData.january y) else none,
    if required then some ⟨y+1,3,31⟩ else none,if required then some ⟨y+1,5,31⟩ else none,
    if mayPenalize q then 50*q.caPeopleProvidedMEC else 0⟩
theorem employer_relief (q : ReportFacts) (employer : q.responsible = .employerSponsor)
    (filed : q.carrierFiledForEmployer) : (dates q).caMustReport = false ∧
        (dates q).caPotentialAgencyFilingPenalty = 0 := by simp [dates,mayPenalize,mustCA,employer,filed]
theorem requesting_is_separate (q : ReportFacts) (d : Option Date) :
    (dates {q with us := {q.us with requested := d}}).caStillMustProvideWrittenStatement =
      (dates q).caStillMustProvideWrittenStatement := rfl
def covered : Article "CA:61005" := ⟨onFacts dates⟩
def limitedCollection : Article "CA:61025" :=
  ⟨direct (fun failedPayingPenalty : Bool => failedPayingPenalty)
    (fun _ => "No criminal prosecution or penalty for nonpayment. No notice of lien or levy on real property. Article 1 starting at 19201 inapplicable.")⟩
def intent5000A : Article "CA:61030" :=
  ⟨direct (fun q : Bool × Bool => q.1 && !q.2)
    (fun (_regulationAsOf20171215,_conflictWithStateLawOrRule) => "Legislature intends regulation to apply.")⟩
def collected : Article "CA:61035" :=
  ⟨direct (fun year : Nat => year≥2023)
    (fun year => (California.Date.mk year 7 1,"Health Care Affordability Reserve Fund"))⟩
def otherProvision : Article "CA:61040" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2) (fun (_invalidity,_remainderOperable) => "Remainder unaffected.")⟩
def publication : Article "CA:61045" :=
  ⟨onFacts (fun (_year : Nat) => ["FTB annual income-level counts and average",
      "county and state counts","penalties collected","frequent exemptions","61005(j) counts and collections"])⟩
def legislature : Article "CA:61050" :=
  ⟨direct (fun year : Nat => year≥2022) (fun year => California.Date.mk year 3 1)⟩
def notify (q : ReportFacts) : Except String Notices := do
  if !q.reviewed2017StateBaselineAndCurrentExceptions || q.us.year != 2025 ||
     q.us.requested.any (fun v => !v.valid) || !q.us.otherwiseRegularDeadline.valid ||
     (q.carrierFiledForEmployer && q.responsible != .employerSponsor) ||
     (q.failedStateAgencyFilingAfterAutomaticExtensionAndHolidayRules && !mustCA q) then
    throw "Confirm responsibility, sufficiency of written notice, holiday rules and actual filing failure."
  return dates q
def provider (requested carrierFiled missing : Bool) : ReportFacts :=
  ⟨.employerSponsor,43,carrierFiled,false,missing,
    ⟨2025,!carrierFiled,true,true,if requested then some ⟨2026,3,2⟩ else none,⟨2026,3,2⟩⟩,true⟩
end TaxLaw.Mandated
