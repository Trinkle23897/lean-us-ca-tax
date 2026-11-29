import TaxLaw.AirportValue
namespace TaxLaw.Parcel
open SourceReading Procedure Merchants Lean
structure Mailing where
  propertyFilingForSpecifiedTimeAndDate : Bool
  explicitSection166Override : Bool
  first : Date
  through : Date
  usMailProperAndPrepaid : Bool
  postOfficeCancelled : Option Date
  agencySatisfiedMailedOn : Option Date
  assertion : Option Date
  concernsPropertyStatementOr531TaxpayerStatement : Bool
  deriving Repr,ToJson,FromJson
def inPeriod (x : Mailing) (d : Date) := x.first.stamp ≤ d.stamp && d.stamp ≤ x.through.stamp
def assertionOut (x : Mailing) := !x.concernsPropertyStatementOr531TaxpayerStatement &&
  x.assertion.any (fun d => d.stamp > (months x.through 12).stamp)
def timelyVia166 (x : Mailing) :=
  x.propertyFilingForSpecifiedTimeAndDate && !x.explicitSection166Override &&
    x.usMailProperAndPrepaid && (x.postOfficeCancelled.any (inPeriod x) ||
       (!assertionOut x && x.agencySatisfiedMailedOn.any (inPeriod x)))
def cancellation : Article "CA:166" := ⟨onFacts (fun x => (timelyVia166 x,assertionOut x))⟩
inductive Hearing where
  | principalSingleFamilyQualifying | escapeOther
  | escapeOmittedOwnership | escapeOmittedBusiness | escapeNoBuildingPermit | other
  deriving Repr,DecidableEq,ToJson,FromJson
def presumes (info : Bool) (kind : Hearing) :=
  info && (kind == .principalSingleFamilyQualifying || kind == .escapeOther)
def hearingRule : Article "CA:167" := ⟨onFacts (fun s : Bool × Hearing => presumes s.1 s.2)⟩
theorem omission_bars (info : Bool) : presumes info .escapeOmittedBusiness = false ∧
    presumes info .escapeOmittedOwnership = false ∧ presumes info .escapeNoBuildingPermit = false := by
  cases info <;> decide
structure AssessmentAppeal where
  mailing : Mailing
  allStatutorilyRequiredInformationSupplied : Bool
  hearing : Hearing
  deriving Repr,ToJson,FromJson
structure EvidenceReport where
  filingInTimeByMailRule : Bool
  statementOrAffidavitTooLate : Bool
  rebuttableTaxpayerPresumptionAtHearing : Bool
  deriving Repr,DecidableEq,ToJson
def argue (s : AssessmentAppeal) : Except String EvidenceReport := do
  let x := s.mailing
  let events := [x.first,x.through] ++ x.assertion.toList ++ x.agencySatisfiedMailedOn.toList ++ x.postOfficeCancelled.toList
  if !events.all (·.valid) || x.first.stamp > x.through.stamp ||
      (assertionOut x && x.agencySatisfiedMailedOn.isSome) then
    throw "Verify original dates and any timely evidence independent of a late affidavit."
  return ⟨timelyVia166 x,assertionOut x,presumes s.allStatutorilyRequiredInformationSupplied s.hearing⟩
def envelope (day : Nat) (appeal : Hearing) : AssessmentAppeal :=
  ⟨⟨true,false,⟨2025,7,2⟩,⟨2025,9,15⟩,true,some ⟨2025,9,day⟩,none,none,false⟩,true,appeal⟩
structure Minimal where
  lienDate : Date
  countyAdoptedAndStillEffective : Option Date
  lawfulUniformMaximumThisClass : Nat
  on52List : Bool
  costsExceedAllProceeds : Bool
  adjustedBaseOrPersonalFull : Nat
  possessory : Bool
  temporaryAndTransitoryListedPublicVenue : Bool
  newConstructionIncluded : Bool
  deriving Repr,ToJson,FromJson
def stateMaximum (p : Minimal) :=
  if p.possessory && !p.newConstructionIncluded && p.lienDate.year ≥ 2020 &&
       (p.lienDate.year < 2030 || p.temporaryAndTransitoryListedPublicVenue) then 50000 else 10000
def low (p : Minimal) :=
  !p.on52List && p.costsExceedAllProceeds && p.countyAdoptedAndStillEffective.any (fun d => d.stamp ≤ p.lienDate.stamp) &&
    p.adjustedBaseOrPersonalFull ≤ min (stateMaximum p) p.lawfulUniformMaximumThisClass
def lowCost : Article "CA:155.20" :=
  ⟨direct low (fun _ => "Assessor may omit from roll or enroll and exempt")⟩
theorem added_value (p : Minimal) (has : p.newConstructionIncluded) (ok : low p) :
    p.adjustedBaseOrPersonalFull ≤ 10000 := by
  simp [low,stateMaximum,has] at ok
  omega
end TaxLaw.Parcel
