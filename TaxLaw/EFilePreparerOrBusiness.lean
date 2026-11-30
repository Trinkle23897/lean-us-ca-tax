import TaxLaw.RegulatingMachineReadableFiling
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open ReturnsData (Workload)

structure StatePreparer where
  system : Workload
  dueCalendarYear : Nat
  compensatedPreparerOrEmployer : Bool
  exclusively7701a36BActs : Bool
  identifierRequiredHere : Bool
  part10OriginalUnder18501 : Bool
  filedInRequiredCalendarYearIgnoringExtensions : Bool
  deriving Repr, ToJson, FromJson

def preparerCA (p : StatePreparer) :=
   p.compensatedPreparerOrEmployer && !p.exclusively7701a36BActs && p.identifierRequiredHere

def stateMagnetic (m : StatePreparer) :=
   m.dueCalendarYear≥2004 && m.part10OriginalUnder18501 && preparerCA m && ReturnsData.caElectronic m.system

def individualUse (q : StatePreparer) : Plan MediaEffect :=
 let w := q.system
 let worker := preparerCA q
 let active := q.dueCalendarYear≥2004
 let small := w.caPreviousCalendarYearIndividualOriginalsPrepared≤25
 ⟨"18621.9",[
   [clause True False (.requiredBySpecifiedRules (stateMagnetic q)),
    media (stateMagnetic q) false
     "Mandate covers all acceptable personal returns this and following years, subject to cessation."],
   [media true false "Use section's preparer, return and software definitions."],
   [media worker false "Covered Part 10 return preparer."],
   [media q.compensatedPreparerOrEmployer q.exclusively7701a36BActs
      "Prepares for pay or employs another to do so. §7701(a)(36)(B)(i)–(iv) alone excluded here and from §19170."],
   [media q.identifierRequiredHere false "Prepares Part 10 returns and must supply identifying number."],
   [media q.part10OriginalUnder18501 (!q.filedInRequiredCalendarYearIgnoringExtensions)
       "Count as timely original in year of required filing ignoring extensions."],
   [media (q.part10OriginalUnder18501 && w.caAcceptableOriginal) false
      "Authorized electronic original. Identification guidance exempt from Government Code §§11340 et seq."],
   [media true false "Software covers accounting, return preparation and tax compliance."],
   [media small false "Previous year's volume removes mandate."],
   [media active false "Applies from required filing dates in 2004."],
   [media (!active) false "No retroactive mandate before 2004."]]⟩

inductive BusinessReturnType where
 | article2 | under18633 | under18633_5 | article3Exempt | unrelated23771 | other
 deriving DecidableEq, Repr, ToJson, FromJson

inductive WaiverGround where
 | complexFormOrSoftwareInadequacy | financialBurden | reasonableCauseWithoutWillfulNeglect
 | otherInabilityFoundByFTB | none
 deriving DecidableEq, Repr, ToJson, FromJson

structure BusinessMedia where
  yearBegan : Nat
  yearDue : Nat
  companyPartnershipLLCorExemptOrganization : Bool
  originalOrAmended : Bool
  reasonToFile : BusinessReturnType
  complianceOrReturnSoftwareUsed : Bool
  finding : WaiverGround
  requestedForThisReturnAndYear : Bool
  ftbGranted : Bool
  deriving Repr, ToJson, FromJson

def acceptableBusiness (x : BusinessMedia) :=
  x.originalOrAmended && x.reasonToFile  !=  .unrelated23771 && x.reasonToFile  !=  .other

def wouldMandate (x : BusinessMedia) :=
  x.yearBegan≥2014 && x.yearDue≥2015 && x.companyPartnershipLLCorExemptOrganization &&
    acceptableBusiness x && x.complianceOrReturnSoftwareUsed

def requestWaiver (x : BusinessMedia) :=
   wouldMandate x && x.requestedForThisReturnAndYear && x.finding  !=  .none

def useMediaBusiness (x : BusinessMedia) := wouldMandate x && !(requestWaiver x && x.ftbGranted)

theorem waiver_needs_action (x : BusinessMedia) (mandate : wouldMandate x) :
   useMediaBusiness x=false ↔ x.requestedForThisReturnAndYear ∧ x.finding ≠ .none ∧ x.ftbGranted := by
  simp [useMediaBusiness,requestWaiver,mandate,and_assoc]

def businessUse (x : BusinessMedia) : Plan MediaEffect :=
 ⟨"18621.10",[
   [clause True False (.requiredBySpecifiedRules (useMediaBusiness x)),
    media (useMediaBusiness x) false "File in electronic form and manner prescribed by FTB."],
   [media true false "Definitions specific to business returns."],
   [media (acceptableBusiness x) false "Covered original or amendment. Exclude unrelated-income return under §23771."],
   [media x.companyPartnershipLLCorExemptOrganization false
     "Business entity including S company, exempt organization, partnership or LLC."],
   [media x.complianceOrReturnSoftwareUsed false "Tax compliance or return software."],
   [media true false "Electronic includes Internet, cloud and electronic information delivery."],
   [media (x.finding == .complexFormOrSoftwareInadequacy) false "Inability to e-file from software or complexity."],
   [media (wouldMandate x) false "Business may request an annual waiver for this return.",
    media (requestWaiver x) false "FTB may waive on finding inability to comply. Grounds are nonexclusive."],
   [media (x.yearDue≥2015) false "Required filing date on or after January 1, 2015."]]⟩

def caPreparer (count : Nat) : StatePreparer :=
   ⟨workloadExample 11 count,2026,true,false,true,true,true⟩

def entityApplicant (granted : Bool) : BusinessMedia :=
   ⟨2025,2026,true,true,.under18633_5,true,.complexFormOrSoftwareInadequacy,true,granted⟩

theorem different_thresholds :
   stateMagnetic (caPreparer 25)=false ∧ stateMagnetic (caPreparer 26)=true ∧
   mustUseMedia (preparerScenario 11)=true ∧ useMediaBusiness (entityApplicant false)=true ∧
   useMediaBusiness (entityApplicant true)=false := by decide +kernel

inductive MediaQuery where
 | federalMedium (filer : FederalPreparer)
 | stateMedium (worker : StatePreparer)
 | businessMedium (company : BusinessMedia)
 deriving Repr, ToJson, FromJson

def returnsMedium : MediaQuery → Plan MediaEffect
 | .federalMedium q => forms6011 q
 | .stateMedium q => individualUse q
 | .businessMedium q => businessUse q

abbrev MediaQueryOutcome := Judgments MediaEffect
abbrev filingMediaRule := readPlan returnsMedium

theorem filingMedia_cases (k : String) (x : MediaQuery) (v : MediaQueryOutcome) :
    resolve (filingMediaRule k) x=some v ↔ permits (filingMediaRule k) x v :=
  prescribed_effect (filingMediaRule k) x v
end TaxLaw.CodeConstructionLaw
