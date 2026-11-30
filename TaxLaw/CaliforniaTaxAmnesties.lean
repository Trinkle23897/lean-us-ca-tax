import TaxLaw.InitiativeAppeals
import TaxLaw.AmnestyInterestSurcharge
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ApplicationsForAmnestyQuestion where
  | ca7072 (facts : RemissionApplication)
  | ca7073 (facts : RemissionApplication)
  | ca19732 (facts : RemissionApplication)
  | ca19733 (facts : RemissionApplication)
  | ca19735 (facts : RemissionPublication)
  | ca19736 (facts : RemissionPublication)
  deriving Repr, ToJson, FromJson

def applicationsForAmnestyPlan : ApplicationsForAmnestyQuestion → Plan Effect
  | .ca7072 x => remissionBarRows "7072" x
  | .ca7073 x => performanceRows "7073" x
  | .ca19732 x => remissionBarRows "19732" x
  | .ca19733 x => performanceRows "19733" x
  | .ca19735 x => remissionPublicityRows "19735" x
  | .ca19736 x => remissionPublicityRows "19736" x

abbrev applicationsForAmnestyRule := readPlan applicationsForAmnestyPlan
theorem applicationsForAmnesty_cases (key : String) (x : ApplicationsForAmnestyQuestion) (v : Judgments Effect) :
    resolve (applicationsForAmnestyRule key) x = some v ↔ permits (applicationsForAmnestyRule key) x v :=
  prescribed_effect _ _ _

inductive AmnestyInterestChargesQuestion where
  | ca7074 (facts : RemissionSurchargeLot)
  | ca19777x5 (facts : RemissionSurchargeLot)
  deriving Repr, ToJson, FromJson

def amnestyInterestChargesPlan : AmnestyInterestChargesQuestion → Plan Effect
  | .ca7074 x => amnestyChargeRows "7074" x
  | .ca19777x5 x => amnestyChargeRows "19777.5" x

abbrev amnestyInterestChargesRule := readPlan amnestyInterestChargesPlan
theorem amnestyInterestCharges_cases (key : String) (x : AmnestyInterestChargesQuestion) (v : Judgments Effect) :
    resolve (amnestyInterestChargesRule key) x = some v ↔ permits (amnestyInterestChargesRule key) x v :=
  prescribed_effect _ _ _

inductive VoluntaryCorrectionQuestion where
  | ca19751 (facts : VoluntaryInitiative)
  | ca19761 (facts : VoluntaryInitiative)
  | ca19753 (facts : VoluntaryInitiative)
  | ca19763 (facts : VoluntaryInitiative)
  | ca19754 (facts : VoluntaryInitiative)
  | ca19764 (facts : VoluntaryInitiative)
  | ca19762 (facts : VoluntaryInitiative)
  | ca19752 (facts : VCIClaimReview)
  deriving Repr, ToJson, FromJson

def voluntaryCorrectionPlan : VoluntaryCorrectionQuestion → Plan Effect
  | .ca19751 x => programContactRows "19751" x
  | .ca19761 x => programContactRows "19761" x
  | .ca19753 x => voluntaryExclusionsRows "19753" x
  | .ca19763 x => voluntaryExclusionsRows "19763" x
  | .ca19754 x => voluntaryPerformanceRows "19754" x
  | .ca19764 x => voluntaryPerformanceRows "19764" x
  | .ca19762 x => finalVCIRows "19762" x
  | .ca19752 x => appealVCIRows "19752" x

abbrev voluntaryCorrectionRule := readPlan voluntaryCorrectionPlan
theorem voluntaryCorrection_cases (key : String) (x : VoluntaryCorrectionQuestion) (v : Judgments Effect) :
    resolve (voluntaryCorrectionRule key) x = some v ↔ permits (voluntaryCorrectionRule key) x v :=
  prescribed_effect _ _ _

inductive AvoidancePeriodsAndChargesQuestion where
  | ca19755 (facts : ExtendedAvoidancePeriod)
  | ca19777 (facts : PostContactAssessment)
  deriving Repr, ToJson, FromJson

def avoidancePeriodsAndChargesPlan : AvoidancePeriodsAndChargesQuestion → Plan Effect
  | .ca19755 x => extendedLimitRows "19755" x
  | .ca19777 x => postContactRows "19777" x

abbrev avoidancePeriodsAndChargesRule := readPlan avoidancePeriodsAndChargesPlan
theorem avoidancePeriodsAndCharges_cases (key : String) (x : AvoidancePeriodsAndChargesQuestion) (v : Judgments Effect) :
    resolve (avoidancePeriodsAndChargesRule key) x = some v ↔ permits (avoidancePeriodsAndChargesRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
