import TaxLaw.QualificationNotices
import TaxLaw.CashWithoutClaimedOwner
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ReceivershipAndBankruptcyQuestion where
  | ca19088 (facts : InsolvencyFile)
  | ca19089 (facts : OfficerNotice)
  | ca19090 (facts : InsolvencyFile)
  | ca19091 (facts : InsolvencyFile)
  | ca19092 (facts : EmergencyRegulation)
  deriving Repr, ToJson, FromJson

def receivershipAndBankruptcyPlan : ReceivershipAndBankruptcyQuestion → Plan Effect
  | .ca19088 x => insolvencyDeficiencyRows "19088" x
  | .ca19089 x => officerNoticeRows "19089" x
  | .ca19090 x => insolvencyDeficiencyRows "19090" x
  | .ca19091 x => insolvencyDeficiencyRows "19091" x
  | .ca19092 x => emergencyRegulationRows "19092" x

abbrev receivershipAndBankruptcyRule := readPlan receivershipAndBankruptcyPlan
theorem receivershipAndBankruptcy_cases (key : String) (x : ReceivershipAndBankruptcyQuestion) (v : Judgments Effect) :
    resolve (receivershipAndBankruptcyRule key) x = some v ↔ permits (receivershipAndBankruptcyRule key) x v :=
  prescribed_effect _ _ _

inductive CashJeopardyQuestion where
  | ca19093 (facts : UnclaimedCash)
  deriving Repr, ToJson, FromJson

def cashJeopardyPlan : CashJeopardyQuestion → Plan RegionalEffect
  | .ca19093 x => taxableCashRows "19093" x

abbrev cashJeopardyRule := readPlan cashJeopardyPlan
theorem cashJeopardy_cases (key : String) (x : CashJeopardyQuestion) (v : Judgments RegionalEffect) :
    resolve (cashJeopardyRule key) x = some v ↔ permits (cashJeopardyRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
