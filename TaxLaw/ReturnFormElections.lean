import TaxLaw.BeforeIncomeTaxFiling
import TaxLaw.ReturnDates
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Returns (Checkboxes)
open California (Date)
deriving instance Repr, ToJson, FromJson for Checkboxes

-- No personal identifiers enter the model. An authorization concerns
-- this individual only, even when a joint return has two signatures.
structure RegistryContact where
  own : Checkboxes
  transferDay : Date
  registryReceived : Option Date
  deriving Repr, ToJson, FromJson

def registryCheckbox (q : Checkboxes) := q.returnYear≥2025 && q.residentReturn

-- At day precision take the sharing year to begin on the signature date
-- and end immediately before its anniversary. Keep the end date explicit.
def mayDisclose (s : RegistryContact) :=
  registryCheckbox s.own && s.transferDay.valid && s.transferDay.year≥2026 &&
   s.own.signed.stamp≤s.transferDay.stamp &&
   (Returns.consentEnd s.own).any (fun d => s.transferDay.stamp<d.stamp)

def enrollmentDue (x : RegistryContact) :=
  if mayDisclose x then (x.registryReceived.filter (fun r =>
    r.valid && r.stamp≥x.transferDay.stamp)).map (California.Statute.plusDays 30)
  else none

theorem disclosure_needs_own_consent (s : RegistryContact) (h : mayDisclose s) :
    s.own.ownWrittenConsent ∧ s.own.residentReturn ∧ s.own.returnYear≥2025 ∧
    s.own.signed.valid ∧ s.transferDay.year≥2026 := by
  simp [mayDisclose,registryCheckbox,Returns.consentEnd] at h
  grind

def registeredConsent (yes : Bool) : RegistryContact :=
   ⟨⟨2025,true,⟨2026,3,5⟩,yes⟩,⟨2026,5,9⟩,some ⟨2026,5,10⟩⟩

theorem consents_separate :
   enrollmentDue (registeredConsent true)=some ⟨2026,6,9⟩ ∧
   enrollmentDue (registeredConsent false)=none ∧
   mayDisclose {registeredConsent true with transferDay:=⟨2027,3,6⟩}=false :=
    by decide +kernel

inductive ReturnForm where
 | charitiesOnSchedule (authorizedByLaw : Bool)
 | lowCostCoverage (yearsBeginning : Nat) (individualIncomeReturn interestAndAuthorization : Bool)
 | annualOrganQuestion (box : Checkboxes)
 | registryDisclosure (individual : RegistryContact)
 | withholdingReturns (requiredEmployer : Bool)
 deriving Repr, ToJson, FromJson

def formDesign : ReturnForm → Plan FilingEffect
 | .charitiesOnSchedule allowed => sentence "18542"
    (fileNotice allowed false "FTB may use a separate schedule for designated contributions. Attach it to the primary form.")
 | .lowCostCoverage y individual selected =>
   let scope := y≥2023 && individual
   ⟨"18543",[[fileNotice scope false "Provide checkbox for no-cost or low-cost coverage interest and authorization.",
     fileNotice (scope && selected) false
        "Authorize sharing with the California Health Benefit Exchange for Government Code §100720(b) notice."]]⟩
 | .annualOrganQuestion q =>
   ⟨"18544",[
     [fileNotice (registryCheckbox q) false
       "Include individual consent boxes on resident returns for enrollment and sharing under §19572.5.",
      clause (registryCheckbox q ∧ (Returns.consentEnd q).isSome) False (.lastDate (Returns.consentEnd q))],
     [fileNotice true false "FTB and registry must agree on the form language in a memorandum of understanding."],
     [fileNotice true false "Registry established under Health and Safety Code §7150.90."]]⟩
 | .registryDisclosure x =>
   let provide := mayDisclose x
   ⟨"19572.5",[
     [fileNotice provide false "Annual transfer to Donate Life California despite §19542."],
     [fileNotice provide false "Individual's name."],
     [fileNotice provide false "Individual's address."],
     [fileNotice provide false "Individual's date of birth."],
     [fileNotice provide false "Final four Social Security number digits."],
     [fileNotice x.registryReceived.isSome false "Use FTB information only for registry administration."],
     [clause (enrollmentDue x).isSome False (.lastDate (enrollmentDue x))],
     [fileNotice true false "Consistent FTB data sharing agreement required by January 1, 2025."],
     [fileNotice true false "Use the nonprofit designated under Health and Safety Code §7150.90."]]⟩
 | .withholdingReturns required => sentence "18551" (fileNotice required false
       "Employer must comply with Unemployment Insurance Code §13021 filing and remittance rules.")

abbrev ReturnFormOutcome := Judgments FilingEffect
abbrev formContentsRule := readPlan formDesign

theorem formContents_cases (k : String) (x : ReturnForm) (v : ReturnFormOutcome) :
    resolve (formContentsRule k) x=some v ↔ permits (formContentsRule k) x v :=
  prescribed_effect (formContentsRule k) x v
end TaxLaw.CodeConstructionLaw
