import TaxLaw.InboundAndOffshoreReports
import TaxLaw.CombinedBusinessRecords
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DisclosureAuthorityAndDefaultsQuestion where
  | ca19191 (facts : DisclosureAccount)
  | ca19192 (facts : ApplicantProfile)
  | ca19194 (facts : DisclosureAccount)
  deriving Repr, ToJson, FromJson

def disclosureAuthorityAndDefaultsPlan : DisclosureAuthorityAndDefaultsQuestion → Plan Effect
  | .ca19191 x => disclosureAuthorityRows "19191" x
  | .ca19192 x => disclosureProfileRows "19192" x
  | .ca19194 x => nullityRows "19194" x

abbrev disclosureAuthorityAndDefaultsRule := readPlan disclosureAuthorityAndDefaultsPlan
theorem disclosureAuthorityAndDefaults_cases (key : String) (x : DisclosureAuthorityAndDefaultsQuestion) (v : Judgments Effect) :
    resolve (disclosureAuthorityAndDefaultsRule key) x = some v ↔ permits (disclosureAuthorityAndDefaultsRule key) x v :=
  prescribed_effect _ _ _

inductive InternationalInformationPenaltiesQuestion where
  | ca19141x2 (facts : StateForeignCopy)
  | ca19141x5 (facts : InternationalCase)
  deriving Repr, ToJson, FromJson

def internationalInformationPenaltiesPlan : InternationalInformationPenaltiesQuestion → Plan Effect
  | .ca19141x2 x => ownedEntityRows "19141.2" x
  | .ca19141x5 x => internationalReportRows "19141.5" x

abbrev internationalInformationPenaltiesRule := readPlan internationalInformationPenaltiesPlan
theorem internationalInformationPenalties_cases (key : String) (x : InternationalInformationPenaltiesQuestion) (v : Judgments Effect) :
    resolve (internationalInformationPenaltiesRule key) x = some v ↔ permits (internationalInformationPenaltiesRule key) x v :=
  prescribed_effect _ _ _

inductive UnitaryBusinessRecordsQuestion where
  | ca19141x6 (facts : CombinedRecordInquiry)
  deriving Repr, ToJson, FromJson

def unitaryBusinessRecordsPlan : UnitaryBusinessRecordsQuestion → Plan Effect
  | .ca19141x6 x => combinedRecordsRows "19141.6" x

abbrev unitaryBusinessRecordsRule := readPlan unitaryBusinessRecordsPlan
theorem unitaryBusinessRecords_cases (key : String) (x : UnitaryBusinessRecordsQuestion) (v : Judgments Effect) :
    resolve (unitaryBusinessRecordsRule key) x = some v ↔ permits (unitaryBusinessRecordsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
