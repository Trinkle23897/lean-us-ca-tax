import TaxLaw.ResearchAcrossEditions
namespace TaxLaw.ExpenseLaw
open Lean
inductive Location where
 | california | otherUnitedStates | puertoRicoOrPossession | foreign
 deriving DecidableEq, Repr, ToJson, FromJson

/-- Test each business component and any separate process.
    Expense qualification uses the applicable R&E edition.
    Split funded and unfunded activity before the test. -/
structure Inquiry where
  location : Location
  eligibleResearchExpense : Bool
  technologicalDiscoveryForNewOrImprovedComponent : Bool
  substantiallyAllElementsOfExperimentation : Bool
  functionPerformanceReliabilityOrQuality : Bool
  styleTasteCosmeticOrSeasonal : Bool
  afterCommercialProduction : Bool
  adaptsToCustomer : Bool
  reproducesExistingComponent : Bool
  surveyManagementMarketingRoutineDataOrTesting : Bool
  socialSciencesArtsOrHumanities : Bool
  fundedByOthers : Bool
  internalUseSoftware : Bool
  useInQualifiedResearchOrEligibleProduction : Bool
  regulatorySoftwareException : Bool
  deriving Repr, ToJson, FromJson

def geographic (ca : Bool) (x : Inquiry) :=
 if ca then x.location==.california else x.location != .foreign

def qualifiedInquiry (ca : Bool) (x : Inquiry) :=
  x.eligibleResearchExpense && x.technologicalDiscoveryForNewOrImprovedComponent &&
  x.substantiallyAllElementsOfExperimentation && x.functionPerformanceReliabilityOrQuality &&
  !x.styleTasteCosmeticOrSeasonal && !x.afterCommercialProduction && !x.adaptsToCustomer &&
  !x.reproducesExistingComponent && !x.surveyManagementMarketingRoutineDataOrTesting &&
  !x.socialSciencesArtsOrHumanities && !x.fundedByOthers && geographic ca x &&
  (!x.internalUseSoftware || x.useInQualifiedResearchOrEligibleProduction || x.regulatorySoftwareException)

def Section41d (ca : Bool) (x : Inquiry) :=
   x.location≠.foreign ∧ (ca → x.location=.california) ∧
   x.eligibleResearchExpense ∧ x.technologicalDiscoveryForNewOrImprovedComponent ∧
   x.functionPerformanceReliabilityOrQuality ∧ x.substantiallyAllElementsOfExperimentation ∧
   ¬(x.styleTasteCosmeticOrSeasonal ∨ x.fundedByOthers ∨ x.afterCommercialProduction ∨
     x.adaptsToCustomer ∨ x.reproducesExistingComponent ∨ x.socialSciencesArtsOrHumanities ∨
     x.surveyManagementMarketingRoutineDataOrTesting) ∧
   (x.internalUseSoftware → x.useInQualifiedResearchOrEligibleProduction ∨ x.regulatorySoftwareException)

theorem technical_and_location (ca : Bool) (x : Inquiry) (v : Bool) :
   some (qualifiedInquiry ca x)=some v ↔ (v ↔ Section41d ca x) := by
   cases v <;> simp [qualifiedInquiry,Section41d,geographic] <;> grind

/-- Contract categories are after the law-specific qualification
    tests. There can be both a qualifying consortium and a
    qualifying energy contract. Apply 100% only federally.
    Input costs are net of disqualified charges for computer use. -/
structure QualifiedCost where
  inquiry : Inquiry
  businessTest : Bool
  approvedPrebusinessPurpose : Bool
  qualifyingWages : Nat
  suppliesIncludingExempt : Nat
  exemption6378 : Nat
  eligibleComputerUse : Nat
  contractedForThisPeriod : Nat
  qualifyingConsortiumForUnrelatedParties : Bool
  energyWithEligibleResearchProvider : Bool
  deriving Repr, ToJson, FromJson

def portionContract (ca : Bool) (x : QualifiedCost) :=
 if !ca && x.energyWithEligibleResearchProvider then 100
 else if x.qualifyingConsortiumForUnrelatedParties then 75 else 65

/-- Dollar inputs. Return cents to preserve the exact statutory
    percentage. No inclusion for research contracted for a later year. -/
def expense41 (ca : Bool) (x : QualifiedCost) :=
  if x.exemption6378>x.suppliesIncludingExempt then none else
  if !qualifiedInquiry ca x.inquiry then some 0 else
  let materials := x.suppliesIncludingExempt - if ca then x.exemption6378 else 0
  let inHouse := if x.businessTest || x.approvedPrebusinessPurpose
                   then x.qualifyingWages+materials+x.eligibleComputerUse else 0
  let outside := if x.businessTest then x.contractedForThisPeriod * portionContract ca x else 0
  some (100*inHouse+outside)

def Amount41 (ca : Bool) (x : QualifiedCost) (v : Nat) :=
  let excluded := if ca then x.exemption6378 else 0
  let payments := x.qualifyingWages+(x.suppliesIncludingExempt-excluded)+x.eligibleComputerUse
  x.exemption6378≤x.suppliesIncludingExempt ∧
   (¬Section41d ca x.inquiry → v=0) ∧ (Section41d ca x.inquiry →
    (x.businessTest → v=100*payments + x.contractedForThisPeriod * portionContract ca x) ∧
    (¬x.businessTest → v=if x.approvedPrebusinessPurpose then 100*payments else 0))

theorem eligible_pool (ca : Bool) (x : QualifiedCost) (v : Nat) :
   expense41 ca x=some v ↔ Amount41 ca x v := by
   have a := (technical_and_location ca x.inquiry _).mp rfl
   simp only [expense41,Amount41,←a]
   cases x.businessTest <;> cases x.approvedPrebusinessPurpose <;>
    cases qualifiedInquiry ca x.inquiry <;> simp <;> grind

theorem no_energy_uplift (x : QualifiedCost) :
   portionContract true x≤75 ∧ (x.energyWithEligibleResearchProvider → portionContract false x=100) := by
    simp [portionContract];grind

def softwareIn (l : Location) : Inquiry :=
   ⟨l,true,true,true,true,false,false,false,false,false,false,false,true,true,false⟩
def researchCost (l : Location) : QualifiedCost :=
   ⟨softwareIn l,true,false,15000,12000,4000,8000,18000,false,true⟩
end TaxLaw.ExpenseLaw
