import TaxLaw.AntipovertyOutreachExchange
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive EitcPublicInformationQuestion where
  | ca19850 (facts : AidAudience)
  | ca19851 (facts : AidAudience)
  | ca19852 (facts : AidAudience)
  | ca19853v20232771 (facts : AidCommunications)
  | ca19853v20232772 (facts : AidCommunications)
  | ca19854 (facts : AidNoticeText)
  | ca19551x3 (facts : OutreachExchange)
  deriving Repr, ToJson, FromJson

def eitcPublicInformationPlan : EitcPublicInformationQuestion → Plan Effect
  | .ca19850 x => antipovertyActRows "19850" x
  | .ca19851 x => antipovertyActRows "19851" x
  | .ca19852 x => antipovertyActRows "19852" x
  | .ca19853v20232771 x => informationalNoticeRows "CA:19853@RTC19853.20232771" false x
  | .ca19853v20232772 x => informationalNoticeRows "CA:19853@RTC19853.20232772" true x
  | .ca19854 x => noticeTextRows "19854" x
  | .ca19551x3 x => exchangeOutreachRows "19551.3" x

abbrev eitcPublicInformationRule := readPlan eitcPublicInformationPlan
theorem eitcPublicInformation_cases (key : String) (x : EitcPublicInformationQuestion) (v : Judgments Effect) :
    resolve (eitcPublicInformationRule key) x = some v ↔ permits (eitcPublicInformationRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
