import TaxLaw.MarketEntries
import TaxLaw.PlanNotices

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for HealthPlans.Continuity
deriving instance Repr, ToJson, FromJson for HealthPlans.Patient
deriving instance Repr, ToJson, FromJson for HealthPlans.Directory
deriving instance Repr, ToJson, FromJson for HealthPlans.Gag
inductive NetworkChange where
  | facility | benefit | contract | none
  deriving Repr, DecidableEq, ToJson, FromJson
structure ContinuingCase where
  scope : HealthPlans.Scope
  patient : HealthPlans.Patient
  change : NetworkChange
  chronic : Bool
  deriving Repr, ToJson, FromJson

structure NetworkListing where
  scope : HealthPlans.Scope
  directory : HealthPlans.Directory
  databaseComplete : Bool
  removalProtocol : Bool
  printedNotice : Bool
  disclosureProvided : Bool
  affirmativeLateResponse : Bool
  normalShareCents : Nat
  deniedShareCents : Nat
  deriving Repr, ToJson, FromJson

structure DesignateProvider where
  scope : HealthPlans.Scope
  pcpAllowed : Bool
  pcpRequired : Bool
  available : Bool
  participating : Bool
  pediatricChild : Bool
  obstetricBenefits : Bool
  protectedSpecialistCare : Bool
  specialistComplies : Bool
  exclusionsApply : Bool
  deriving Repr, ToJson, FromJson

structure FlightReportYear where
  scope : HealthPlans.Scope
  operativeFinalRule : Option California.Date
  disaggregatedFieldsComplete : Bool
  deriving Repr, ToJson, FromJson

structure GagCovenant where
  scope : HealthPlans.Scope
  agreement : HealthPlans.Gag
  annualAttestationFiled : Bool
  deriving Repr, ToJson, FromJson

def continuingCare (x : ContinuingCase) :=
  HealthPlans.applies 9818 x.scope && x.change != .none && HealthPlans.atRisk x.patient

def sharesRestricted (x : NetworkListing) :=
  HealthPlans.applies 9820 x.scope &&
    (HealthPlans.limitCharges x.directory || (x.directory.nonparticipantOtherwiseCovered && x.affirmativeLateResponse))
def providerDesignation (x : DesignateProvider) :=
  HealthPlans.applies 9822 x.scope && (x.pcpAllowed || x.pcpRequired) && x.participating &&
    (x.available || x.pediatricChild)
def specialistAccess (x : DesignateProvider) :=
  HealthPlans.applies 9822 x.scope && x.obstetricBenefits && x.pcpRequired &&
    x.participating && x.protectedSpecialistCare && x.specialistComplies && !x.exclusionsApply

inductive NetworkSafeguard where
  | continuation (offer : Bool) (dates : Option (California.Date × California.Date))
  | listing (requirementsMet : Bool) (applyNetworkDeductible : Bool) (maxShareCents : Option Nat) (excessCents : Nat)
  | primary (choice specialistDirect : Bool)
  | reports (due : Option (California.Date × California.Date)) (fieldsComplete : Bool)
  | contract (barred annualMissing : Bool)
  deriving Repr, DecidableEq, ToJson

def missingSite : NetworkListing :=
  ⟨HealthPlans.ordinary 40,⟨90,2,2,true,24,true,false⟩,true,true,true,true,true,6000,18000⟩

def continueCareValue (x : ContinuingCase) : NetworkSafeguard :=
  .continuation (continuingCare x) (if continuingCare x then HealthPlans.transition x.patient else none)

def listingErrorValue (x : NetworkListing) : NetworkSafeguard :=
  let on := HealthPlans.applies 9820 x.scope
  let limit := sharesRestricted x
  .listing (!on || (HealthPlans.timely x.directory && x.databaseComplete && x.removalProtocol &&
    x.printedNotice && x.disclosureProvided)) limit (if limit then some x.normalShareCents else none)
    (if limit then x.deniedShareCents-x.normalShareCents else 0)

def specialistChoiceValue (x : DesignateProvider) : NetworkSafeguard :=
  .primary (providerDesignation x) (specialistAccess x)

def airUsageYearValue (x : FlightReportYear) : NetworkSafeguard :=
  .reports (if HealthPlans.applies 9823 x.scope then x.operativeFinalRule.map HealthPlans.ambulanceReports else none)
    x.disaggregatedFieldsComplete

def noGagsValue (x : GagCovenant) : NetworkSafeguard :=
  let a := HealthPlans.applies 9824 x.scope
  .contract (a && HealthPlans.barred x.agreement) (a && !x.annualAttestationFiled)


theorem late_affirmative_limit :
    listingErrorValue missingSite = .listing false true (some 6000) 12000 ∧
    listingErrorValue {missingSite with affirmativeLateResponse := false} = .listing false false none 0 := by
  decide +kernel
def continueCareRows (x : ContinuingCase) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := continuingCare x
  let q := x.patient

  List.flatten
    [[[ok a],
      [ok (a && x.change == .facility)],
      [ok (a && x.change == .benefit)],
      [ok (a && x.change == .contract)]],
     List.replicate 4 [ok a],
     [[day (if a then (HealthPlans.transition q).map (·.2) else none)],
      [dateIf a (California.Statute.plusDays 89 q.notice)],
      [dateIf a q.statusEnds],
      [ok (q.course != .unrelated)],
      [ok (q.course != .unrelated)],
      [ok (q.course == .seriousComplex)],
      [ok (q.course == .inpatientOrInstitutional)],
      [ok (q.course == .scheduledNonelectiveOrPostop)],
      [ok (q.course == .pregnancyTreatment)],
      [ok (q.course == .terminalTreatment)],
      [ok (q.course == .seriousComplex)],
      [ok (q.course == .seriousComplex && !x.chronic)]],
     List.replicate 3 [ok (q.course == .seriousComplex && x.chronic)],
     [[ok (q.triggeringTerminationOrParticipationChange && !q.fraudOrQualityExclusion)]]]

def listingErrorRows (x : NetworkListing) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let q := x.directory
  let a := HealthPlans.applies 9820 x.scope
  let limit := sharesRestricted x

  List.flatten
    [[[ok a],
      [countIf a 90],
      [countIf a 1],
      [ok (a && x.databaseComplete)],
      [ok (a && x.printedNotice)],
      [ok a],
      [countIf a 90],
      [ok (a && x.removalProtocol)],
      [countIf a 2],
      [countIf a 1],
      [countIf a 1],
      [countIf a 24]],
     List.replicate 3 [ok (a && x.databaseComplete)],
     [[ok (a && x.printedNotice)],
      [ok (a && x.databaseComplete)],
      [checkIf a "Applicable state safeguards"],
      [pay limit x.normalShareCents],
      [pay limit x.normalShareCents],
      [ok limit],
      [ok limit],
      [ok (limit && q.affirmativelyListedOrRepresentedAsParticipating)],
      [ok (limit && x.affirmativeLateResponse)]],
     List.replicate 6 [ok (a && x.disclosureProvided)]]

def specialistChoiceRows (x : DesignateProvider) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (providerDesignation x)],
   [ok (providerDesignation x && x.pediatricChild)],
   [ok x.exclusionsApply],
   [ok (specialistAccess x)],
   [ok (specialistAccess x)],
   [ok (x.obstetricBenefits && x.pcpRequired)],
   [ok x.obstetricBenefits],
   [ok x.pcpRequired],
   [ok x.exclusionsApply],
   [ok x.exclusionsApply],
   [ok x.specialistComplies]]

def airUsageYearRows (x : FlightReportYear) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let d := if HealthPlans.applies 9823 x.scope then x.operativeFinalRule.map HealthPlans.ambulanceReports else none

  List.flatten
    [[[ok d.isSome],
      [day (d.map (·.1))],
      [day (d.map (·.2))]],
     List.replicate 8 [ok (d.isSome && x.disaggregatedFieldsComplete)]]

def noGagsRows (x : GagCovenant) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let a := HealthPlans.applies 9824 x.scope
  let q := x.agreement

  List.flatten
    [[[ok (a && HealthPlans.barred q)],
      [ok (a && q.barsProviderSpecificInformation && !q.onlyReasonablePublicRestriction)]],
     List.replicate 5 [ok (a && q.barsLawfulDeidentifiedElectronicAccess)],
     [[ok (a && q.barsLawfulBusinessAssociateSharing)],
      [ok (a && q.onlyReasonablePublicRestriction)],
      [ok (a && x.annualAttestationFiled)],
      [traceIf a "Privacy protections preserved"]]]

inductive ProviderSafeguardsQuestion where
  | continueCare (facts : ContinuingCase)
  | listingError (facts : NetworkListing)
  | specialistChoice (facts : DesignateProvider)
  | airUsageYear (facts : FlightReportYear)
  | noGags (facts : GagCovenant)
  deriving Repr, ToJson, FromJson

def providerSafeguardsPlan : ProviderSafeguardsQuestion → Plan TradeEffect
  | .continueCare x => ⟨"US:9818",continueCareRows x⟩
  | .listingError x => ⟨"US:9820",listingErrorRows x⟩
  | .specialistChoice x => ⟨"US:9822",specialistChoiceRows x⟩
  | .airUsageYear x => ⟨"US:9823",airUsageYearRows x⟩
  | .noGags x => ⟨"US:9824",noGagsRows x⟩

abbrev providerSafeguardsRule := readPlan providerSafeguardsPlan
theorem providerSafeguards_cases (k : String) (x : ProviderSafeguardsQuestion) (v : Judgments TradeEffect) :
    resolve (providerSafeguardsRule k) x = some v ↔ permits (providerSafeguardsRule k) x v :=
  prescribed_effect _ _ _

def providerSafeguardsAnswer (x : ProviderSafeguardsQuestion) :=
  some (match x with
    | .continueCare q => continueCareValue q
    | .listingError q => listingErrorValue q
    | .specialistChoice q => specialistChoiceValue q
    | .airUsageYear q => airUsageYearValue q
    | .noGags q => noGagsValue q)

def providerSafeguardsCalcRule (k : String) (x : ProviderSafeguardsQuestion) : Option (Resolution NetworkSafeguard) := do
  let ok : Bool := match x with
    | .continueCare _ => k == "US:9818"
    | .listingError _ => k == "US:9820"
    | .specialistChoice _ => k == "US:9822"
    | .airUsageYear _ => k == "US:9823"
    | .noGags _ => k == "US:9824"
  guard ok
  let r ← providerSafeguardsAnswer x
  return .onlyWhen true r r

theorem providerSafeguardsCalc_exact (k : String) (x : ProviderSafeguardsQuestion) (r : NetworkSafeguard) :
    resolve (providerSafeguardsCalcRule k) x = some r ↔ permits (providerSafeguardsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
