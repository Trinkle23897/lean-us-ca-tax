import TaxLaw.SingleArticleOutcomes
import TaxLaw.AreaGrowth
import TaxLaw.BenefitNotice
import TaxLaw.CarrierScope
import TaxLaw.DeemedFactors
import TaxLaw.DistrictShift
import TaxLaw.EquityAllocation
import TaxLaw.FundChange
import TaxLaw.GroupBenefits
import TaxLaw.IndividualRules
import TaxLaw.MarineYears
import TaxLaw.MultiCounty
import TaxLaw.RestrictedTransfers
import TaxLaw.SchoolExceptions

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificInsuranceTest where
  | byCA_100_2 («yearAndSupplemental75» : Nat × Bool)
  | byCA_100_4 («classYearSupplemental75» : Nat × Nat × Bool)
  | byCA_95_4 («invoiceAndSection33672» : Nat × Nat)
  | byCA_96_19 («facts» : TaxLaw.Allot.Audit)
  | byCA_96_24 («facts» : TaxLaw.Allot.Audit)
  | byCA_96_25 («facts» : TaxLaw.Allot.Audit)
  | byCA_96_27 («facts» : TaxLaw.Allot.Audit)
  | byCA_96_52 («facts» : TaxLaw.Allot.Audit)
  | byCA_96_7 («countyTakesOver1939HealthAndAid» : Bool × Nat)
  | byCA_96_81 («facts» : TaxLaw.Allot.Audit)
  | byCA_97_22 («facts» : TaxLaw.Allot.LocalDistrict)
  | byCA_97_32 («facts» : TaxLaw.Allot.LocalDistrict)
  | byCA_97_35 («facts» : TaxLaw.Allot.Shift)
  | byCA_97_401 («dateAndDeposit» : TaxLaw.Date × Nat)
  | byCA_97_75 («fyCityServiceCost» : Nat × Nat)
  | byCA_97_77 («dateDistrictBondPledgeAtExpenseOf72_73» : TaxLaw.Date × Bool)
  | byCA_98_03 («facts» : TaxLaw.Allot.City)
  | byUS_9834 («facts» : TaxLaw.EmployeePlan.Defaults)
  | byCA_12001 («inPart» : Bool × Bool)
  | byCA_12071 («facts» : TaxLaw.Insurers.Voyage)
  | byCA_12072 («facts» : TaxLaw.Insurers.Port)
  | byCA_12075 («facts» : TaxLaw.Insurers.Port)
  | byCA_12076 («facts» : TaxLaw.Insurers.Port)
  | byCA_12077 («facts» : TaxLaw.Insurers.Port)
  | byCA_12078 («facts» : TaxLaw.Insurers.Port)
  deriving Repr, ToJson, FromJson

inductive SpecificInsuranceResult where
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_100_4 (value : SourceReading.Decision (TaxLaw.Allot.Basis))
  | test (value : SourceReading.Decision (Bool))
  | instruction (value : SourceReading.Decision (String))
  | resultCA_97_401 (value : SourceReading.Decision (String × Nat))
  | resultUS_9834 (value : SourceReading.Decision (TaxLaw.EmployeePlan.DailyCost))
  deriving Repr, ToJson, DecidableEq

def specificInsurancePlan : SpecificInsuranceTest → Plan SpecificInsuranceResult
  | .byCA_100_2 x =>
    ⟨"100.2",[singleArticle Allot.currentFactor.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_100_4 x =>
    ⟨"100.4",[singleArticle Allot.protection.rule .resultCA_100_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_95_4 x =>
    ⟨"95.4",[singleArticle Allot.excludeCost.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_96_19 x =>
    ⟨"96.19",[singleArticle Allot.riverside.rule .resultCA_100_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_96_24 x =>
    ⟨"96.24",[singleArticle Allot.benito.rule .resultCA_100_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_96_25 x =>
    ⟨"96.25",[singleArticle Allot.plumas.rule .resultCA_100_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_96_27 x =>
    ⟨"96.27",[singleArticle Allot.clara.rule .resultCA_100_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_96_52 x =>
    ⟨"96.52",[singleArticle Allot.barbara.rule .resultCA_100_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_96_7 x =>
    ⟨"96.7",[singleArticle Allot.health.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_96_81 x =>
    ⟨"96.81",[singleArticle Allot.oldReport.rule .resultCA_100_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_97_22 x =>
    ⟨"97.22",[singleArticle Allot.transit2.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_97_32 x =>
    ⟨"97.32",[singleArticle Allot.memorial.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_97_35 x =>
    ⟨"97.35",[singleArticle Allot.policeOffset.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_97_401 x =>
    ⟨"97.401",[singleArticle Allot.redevelopment.rule .resultCA_97_401
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_97_75 x =>
    ⟨"97.75",[singleArticle Allot.costsAllowed.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_97_77 x =>
    ⟨"97.77",[singleArticle Allot.protectBase.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_98_03 x =>
    ⟨"98.03",[singleArticle Allot.exceptionFoster.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_9834 x =>
    ⟨"US:9834",[singleArticle HealthPlans.excise.rule .resultUS_9834
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12001 x =>
    ⟨"12001",[singleArticle Insurers.defaultDefinitions.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12071 x =>
    ⟨"12071",[singleArticle Insurers.seaDefinitionsOnly.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12072 x =>
    ⟨"12072",[singleArticle Insurers.currentYearOfProfit.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12075 x =>
    ⟨"12075",[singleArticle Insurers.seaLosses.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12076 x =>
    ⟨"12076",[singleArticle Insurers.seaExpenses.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12077 x =>
    ⟨"12077",[singleArticle Insurers.seaSpecific.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12078 x =>
    ⟨"12078",[singleArticle Insurers.seaGeneral.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificInsuranceRule := readPlan specificInsurancePlan
theorem specificInsurance_cases (k : String) (x : SpecificInsuranceTest) (v : Judgments SpecificInsuranceResult) :
    resolve (specificInsuranceRule k) x = some v ↔ permits (specificInsuranceRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
