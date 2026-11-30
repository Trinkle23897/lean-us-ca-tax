import TaxLaw.ParagraphJudgments
import TaxLaw.RevenueAdministration
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Construction (LocalCash ForwardResult)

inductive Material where
 | humanWholeBlood | humanPlasma | humanBloodProduct | humanBloodDerivative
 | humanBodyPart | other
 deriving Repr, ToJson, FromJson, DecidableEq

def humanBlood (m : Material) :=
  m  !=  .humanBodyPart && m  !=  .other

structure LocalPopulation where
   allocationDay : Date
   census1990Certified : Date
   stateOrCountyGrantOrSubvention : Bool
   generalLawCityCountyClassEleven : Bool
   financeValidatedEstimate1985 : Nat
   annualStateGrowthFactors : List (Nat × Nat)
   deriving Repr, ToJson, FromJson

def annualAdjustment (q : LocalPopulation) :=
   q.annualStateGrowthFactors.foldl
    (fun (s e : Nat × Nat) => (s.1*e.1,s.2*e.2)) (38925,1)

structure Press where
   collectorMustPublish : Bool
   generalCirculation : Bool
   onCollectorsMaintainedSite : Bool
   requiredDuration : Nat
   onlineDuration : Nat
   downloadableNewspaperPDF : Bool
   linkToNewspaperNotice : Bool
   deriving Repr, ToJson, FromJson

structure Unsecured1978 where
   qualifyingLocalGovernmentUnsecuredRoll : Bool
   valueCents : Nat
   rateBasisPoints : Nat
   voterDebtBasisPoints : Nat
   levyPaid : Option Date
   lateChargesOnLevyCents : Nat
   otherTaxUnderXIIIA : Nat
   otherTaxUsing1977SecuredRate : Nat
   readjustedTaxPaid : Option Date
   chargesOnReadjustmentCents : Nat
   deriving Repr, ToJson, FromJson

def before1982 (d : Option Date) := d.any (fun x => x.valid && x.stamp ≤ 19811231)
def assessedExcess (q : Unsecured1978) := q.rateBasisPoints-q.voterDebtBasisPoints-400

inductive RevenueAction where
 | medicalMaterial (article : Material) (heldInBank forMedicalPurpose : Bool)
 | mistakenPayment (cash : LocalCash)
 | specialPopulation (x : LocalPopulation)
 | internetAndNewspaper (x : Press)
 | readjustedCharge (x : Unsecured1978)
 deriving Repr, ToJson, FromJson

inductive RevenueInstruction where
 | exemptForEveryTaxPurpose
 | localOptionAndTimeliness (result : ForwardResult)
 | mustProcessAllClaimsAsDirect | forwardingRequiresLocalResolution
 | use1985PopulationAndAnnualStateGrowth | populationFraction (top bottom : Nat)
 | alsoPublishOnMaintainedSite | minimumAvailability (duration : Nat)
 | permittedPDF | permittedLink | generalCirculationRequired | onlineRequirementMet
 | cancelLevyInterestAndPenaltiesCents (amount : Nat)
 | cancelAdjustmentInterestAndPenaltiesCents (amount : Nat)
 | levyCentsFraction (top bottom : Nat)
 | otherTaxDifference (amount : Int)
 deriving Repr, ToJson, DecidableEq

def procedureSchedule : RevenueAction → Plan RevenueInstruction
 | .medicalMaterial m bank medicine => sentence "33" (clause
       (humanBlood m ∨ (m = .humanBodyPart ∧ bank ∧ medicine)) False .exemptForEveryTaxPurpose)
 | .mistakenPayment q =>
    let within := 0 < q.identifiableAsDirectLocal ∧ q.identifiableAsDirectLocal ≤ q.paidState
    let resolution := q.governingResolutionAcceptingTimeliness ∧ q.resolutionAcceptingClaimsAsDirect
    ⟨"34",[[clause within False .forwardingRequiresLocalResolution,
            clause within (¬resolution) (.localOptionAndTimeliness (Construction.forward q)),
            clause (within ∧ q.stateElectsToForward) (¬resolution) .mustProcessAllClaimsAsDirect]]⟩
 | .specialPopulation q =>
    let a := q.allocationDay
    let inPeriod := a.valid ∧ q.census1990Certified.valid ∧
        19850101 ≤ a.stamp ∧ a.stamp < q.census1990Certified.stamp
    let eligible := inPeriod ∧ q.stateOrCountyGrantOrSubvention ∧
       q.generalLawCityCountyClassEleven ∧ q.financeValidatedEstimate1985=38925
    let data := q.annualStateGrowthFactors.length=a.year-1985 ∧
       q.annualStateGrowthFactors.all (fun s => s.2>0)
    let z := annualAdjustment q
    ⟨"35",[[clause eligible False .use1985PopulationAndAnnualStateGrowth,
            clause (eligible ∧ data) False (.populationFraction z.1 z.2)]]⟩
 | .internetAndNewspaper q =>
    let duty := q.collectorMustPublish
    let posted := q.onCollectorsMaintainedSite ∧ q.requiredDuration ≤ q.onlineDuration ∧
          (q.downloadableNewspaperPDF ∨ q.linkToNewspaperNotice) ∧ q.generalCirculation
    ⟨"36.5",[[clause duty False .alsoPublishOnMaintainedSite],
             [clause duty False (.minimumAvailability q.requiredDuration)],
             [clause (duty ∧ posted) False .onlineRequirementMet],
             [clause duty False .permittedPDF],[clause duty False .permittedLink],
             [clause duty False .generalCirculationRequired]]⟩
 | .readjustedCharge q =>
    let excess := assessedExcess q
    let basis := q.qualifyingLocalGovernmentUnsecuredRoll ∧ 0<excess ∧ 0<q.valueCents
    let change := (q.otherTaxUsing1977SecuredRate:Int)-q.otherTaxUnderXIIIA
    ⟨"37",[[clause (basis ∧ before1982 q.levyPaid) False
              (.cancelLevyInterestAndPenaltiesCents q.lateChargesOnLevyCents)],
            [clause (basis ∧ change≠0 ∧ before1982 q.readjustedTaxPaid) False
              (.cancelAdjustmentInterestAndPenaltiesCents q.chargesOnReadjustmentCents)],
            [clause q.qualifyingLocalGovernmentUnsecuredRoll False
              (.levyCentsFraction (q.valueCents*excess) 10000)],
            [clause basis False (.otherTaxDifference change)]]⟩

theorem bank_restricts_parts_only (m : Material) (bank medical : Bool) :
   claimAt (decidePlan (procedureSchedule (.medicalMaterial m bank medical))) 0 0 =
     some (.enacted .exemptForEveryTaxPurpose) ↔
    m = .humanWholeBlood ∨ m = .humanPlasma ∨ m = .humanBloodProduct ∨ m = .humanBloodDerivative ∨
     (m = .humanBodyPart ∧ bank ∧ medical) := by
  cases m <;> cases bank <;> cases medical <;> decide

theorem state_and_local_share (q : LocalCash) :
   (Construction.forward q).retainedByState+(Construction.forward q).stateSends=q.paidState :=
   Construction.local_conservation q

theorem voting_debt_excluded (q : Unsecured1978) :
   assessedExcess q>0 ↔ q.voterDebtBasisPoints+400<q.rateBasisPoints := by
  unfold assessedExcess
  omega

def publishedDays (days : Nat) : RevenueAction :=
  .internetAndNewspaper ⟨true,true,true,10,days,false,true⟩
def twoRemittances (claims : Bool) : RevenueAction :=
  .mistakenPayment (Construction.mistake claims true)

abbrev RevenueActionOutcome := Judgments RevenueInstruction
abbrev localProcedureRule := readPlan procedureSchedule

theorem localProcedure_cases (k : String) (x : RevenueAction) (v : RevenueActionOutcome) :
    resolve (localProcedureRule k) x=some v ↔ permits (localProcedureRule k) x v :=
  prescribed_effect (localProcedureRule k) x v
end TaxLaw.CodeConstructionLaw
