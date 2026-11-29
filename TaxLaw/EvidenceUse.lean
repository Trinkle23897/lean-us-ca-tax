import TaxLaw.QuarterAmendment
namespace TaxLaw.HistoricalLevies
open SourceReading Procedure Merchants Lean
structure Proceeding where
  naturalPerson : Bool
  directOrIndirectUseOfRequiredInformation : Bool
  criminalEvidenceAgainstThatPerson : Bool
  violationNoLaterThanFilingOrCompiling : Bool
  falseInformationCharge : Bool
def protectedSource (p : Proceeding) := p.naturalPerson &&
 p.directOrIndirectUseOfRequiredInformation && p.criminalEvidenceAgainstThatPerson &&
 p.violationNoLaterThanFilingOrCompiling
def excludedUnder5848 (p : Proceeding) := protectedSource p && !p.falseInformationCharge
theorem false_information_exception (p : Proceeding) (h : p.falseInformationCharge) :
  excludedUnder5848 p = false := by simp [excludedUnder5848,h]

/-- Only the negative legal consequences. The absence of these findings
    gives no authority, license, exemption, or approval. -/
def barred (s : String) := direct (fun established : Bool => established) (fun _ => s)
def recordedOffense (requiredRecord falseEntryMadeOrCaused knew : Bool) :=
 requiredRecord && falseEntryMadeOrCaused && knew
theorem knowledge_required (r f k : Bool) (h : recordedOffense r f k) : k := by
  simp [recordedOffense] at h; grind
def absenceOfApproval : Article "US:5812" :=
  ⟨barred "Finding of possession without required approval violates (b)."⟩
def mandatoryRefusal : Article "US:5822" :=
  ⟨barred "Established illegality under the final sentence requires denial."⟩
def retention : Article "US:5841" :=
  ⟨onFacts (fun q : Bool × Bool =>
   let (registeredAndPossessed,requestedBySecretary) := q
   (registeredAndPossessed, registeredAndPossessed && requestedBySecretary))⟩
def identification : Article "US:5842" :=
  ⟨barred "Noncompliance with the applicable mandatory identification obligation is a chapter violation."⟩
def returns : Article "US:5843" :=
  ⟨barred "Covered regulated businesses are under prescribed record and return obligations."⟩
def importBar : Article "US:5844" :=
  ⟨barred "Without a legally established statutory exception, covered importation is prohibited."⟩
def nonSale : Article "US:5845" :=
  ⟨direct (fun p : Bool × Bool × Bool => p.1 || p.2.1 || p.2.2)
   (fun (_lease,_loan,_gift) => "Included in the definition of transfer under (j).")⟩
def consistent : Article "US:5846" :=
  ⟨onFacts (fun p : Bool × Bool × Nat =>
   let (namedTaxOrStampLaw,inconsistent,taxSection) := p
   namedTaxOrStampLaw && !inconsistent && [5801,5811,5821].contains taxSection)⟩
def independentBarrier : Article "US:5847" :=
  ⟨barred "The separate statutory arms export control requirements remain in force."⟩
def restrictedUse : Article "US:5848" :=
  ⟨checked protectedSource Proceeding.falseInformationCharge (fun _ => true) (fun _ => false) excludedUnder5848 (by intros; simp [excludedUnder5848]; grind)⟩
def reference : Article "US:5849" :=
  ⟨barred "Statutory references to the National Firearms Act refer to chapter 53."⟩
def falseEntry : Article "US:5861" :=
  ⟨onFacts (fun q : Bool × Bool × Bool => recordedOffense q.1 q.2.1 q.2.2)⟩
def maxima : Article "US:5871" :=
  ⟨direct (fun convictedOfChapterViolation : Bool => convictedOfChapterViolation)
   (fun _ => (10000,10,"Statutory maxima in this section, fine or imprisonment or both."))⟩
def noPublicSale : Article "US:5872" :=
  ⟨direct (fun forfeitedForViolation : Bool => forfeitedForViolation)
   (fun _ => "Public sale barred by (b).")⟩
end TaxLaw.HistoricalLevies
