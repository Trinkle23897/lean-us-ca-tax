import TaxLaw.SingleRuleBinding
import TaxLaw.CarrierEnforce
import TaxLaw.CarrierReceipts
import TaxLaw.CarrierRefund
import TaxLaw.CarrierReturns
import TaxLaw.CarrierScope
import TaxLaw.CarrierSuit
import TaxLaw.CoverageLetters
import TaxLaw.EquityAllocation
import TaxLaw.ForeignPolicy
import TaxLaw.GroupBenefits
import TaxLaw.JurisdictionExchange
import TaxLaw.MultiCounty
import TaxLaw.PlanNotices
import TaxLaw.SchoolExceptions

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedInsuranceQuestion where
  | priceComparisonsUS9819 («telephoneGuidance» : Bool) («websiteTool» : Bool) («comparisonAsPracticable» : Bool)
  | regulateUS9833 («hipaa104ConsistentAndNecessaryOrAppropriate» : Bool)
  | taxesAssessedOrAssessableCA12005 («under28AndPart» : Bool)
  | transitionalCA12202_1 («date» : Nat)
  | managedOperativeCA12242 («d» : Nat)
  | retaliatoryAssessCA12288 («isRetaliatory» : Bool)
  | businessEndCA12495 («paidAndDischargedWithCosts» : Bool)
  | territorialJurisdictionCA12833 («anyPartThere» : Bool)
  | suspensionProofCA12834 («certifiedControllerListCopy» : Bool)
  | believedIllegalCA12952 («commissionerDiscoversSuspectAssessment» : Bool)
  | antiInjunctionCA13101 («stateOrOfficerAndInterference» : Bool)
  | drawFundCA13152 («controllerOrder» : Bool)
  | nonadmittedNameCA13201 («underThisPart» : Bool)
  | suspendedCA100_05 («fy» : Nat)
  | residualBenefitCA97_361 («laterYear» : Bool)
  | passthroughCA98_2 («fy» : Nat)
  | earlierChangeCA99_2 («after1979Effective» : Date) («initiated» : Date) («express» : Bool)
  | collectedCA61035 («year» : Nat)
  deriving Repr, ToJson, FromJson

def recordedInsurancePlan : RecordedInsuranceQuestion → Plan Finding
  | .priceComparisonsUS9819 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := HealthPlans.priceComparisons.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"US:9819",[[predicate d]]⟩
  | .regulateUS9833 a0 =>
    let d : SourceReading.Decision String := HealthPlans.regulate.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:9833",[[computed d]]⟩
  | .taxesAssessedOrAssessableCA12005 a0 =>
    let d : SourceReading.Decision String := Insurers.taxesAssessedOrAssessable.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"12005",[[computed d]]⟩
  | .transitionalCA12202_1 a0 =>
    let d : SourceReading.Decision String := Insurers.transitional.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"12202.1",[[computed d]]⟩
  | .managedOperativeCA12242 a0 =>
    let d : SourceReading.Decision String := Insurers.managedOperative.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"12242",[[computed d]]⟩
  | .retaliatoryAssessCA12288 a0 =>
    let d : SourceReading.Decision String := Insurers.retaliatoryAssess.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"12288",[[computed d]]⟩
  | .businessEndCA12495 a0 =>
    let d : SourceReading.Decision String := Insurers.businessEnd.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"12495",[[computed d]]⟩
  | .territorialJurisdictionCA12833 a0 =>
    let d : SourceReading.Decision String := Insurers.territorialJurisdiction.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"12833",[[computed d]]⟩
  | .suspensionProofCA12834 a0 =>
    let d : SourceReading.Decision String := Insurers.suspensionProof.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"12834",[[computed d]]⟩
  | .believedIllegalCA12952 a0 =>
    let d : SourceReading.Decision String := Insurers.believedIllegal.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"12952",[[computed d]]⟩
  | .antiInjunctionCA13101 a0 =>
    let d : SourceReading.Decision String := Insurers.antiInjunction.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"13101",[[computed d]]⟩
  | .drawFundCA13152 a0 =>
    let d : SourceReading.Decision String := Insurers.drawFund.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"13152",[[computed d]]⟩
  | .nonadmittedNameCA13201 a0 =>
    let d : SourceReading.Decision String := Insurers.nonadmittedName.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"13201",[[computed d]]⟩
  | .suspendedCA100_05 a0 =>
    let d : SourceReading.Decision String := Allot.suspended.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"100.05",[[computed d]]⟩
  | .residualBenefitCA97_361 a0 =>
    let d : SourceReading.Decision String := Allot.residualBenefit.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"97.361",[[computed d]]⟩
  | .passthroughCA98_2 a0 =>
    let d : SourceReading.Decision String := Allot.passthrough.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"98.2",[[computed d]]⟩
  | .earlierChangeCA99_2 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Allot.earlierChange.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"99.2",[[predicate d]]⟩
  | .collectedCA61035 a0 =>
    let d : SourceReading.Decision (Date × String) := Mandated.collected.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"61035",[[computed d]]⟩

def recordedInsuranceRule := readPlan recordedInsurancePlan
theorem recordedInsurance_cases (k : String) (x : RecordedInsuranceQuestion) (v : Judgments Finding) :
    resolve (recordedInsuranceRule k) x = some v ↔ permits (recordedInsuranceRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
