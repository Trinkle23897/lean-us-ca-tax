import TaxLaw.NonrecognitionOnClaims

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TransferEvents where
  | sec18031_5 (facts : Disposition.Transition)
  | sec18036 (facts : Disposition.CAChange)
  | sec18039 (facts : Disposition.FormerBasis)
  | sec18042 (facts : ShareElectionYear)
  | sec18171 (facts : Nat × String)
  | sec18171_5 (facts : Nat)
  | sec18178 (facts : Assets.OID)
  | secUS_1031 (facts : ExchangeStage)
  | secUS_1032 (facts : Disposition.OwnStock × Bool)
  | secUS_1035 (facts : ExchangeGainLaw.Policies)
  | secUS_1036 (facts : ExchangeGainLaw.Equity)
  | secUS_1037 (facts : Disposition.Obligation)
  | secUS_1052 (facts : Disposition.FormerBasis)
  deriving Repr, ToJson, FromJson

def transferUnderAct : TransferEvents → Plan Effect
  | .sec18031_5 x => ⟨"18031.5",realPropertyOnlyRows x⟩
  | .sec18036 x => ⟨"18036",supplementRows x⟩
  | .sec18039 x => ⟨"18039",basisByAct true x⟩
  | .sec18042 x => ⟨"18042",californiaEmployeeRows x⟩
  | .sec18171 x => ⟨"18171",local1250Rows x⟩
  | .sec18171_5 x => ⟨"18171.5",date1250Rows x⟩
  | .sec18178 x => ⟨"18178",discountRows x⟩
  | .secUS_1031 x => ⟨"US:1031",federalLikeKind x⟩
  | .secUS_1032 x => ⟨"US:1032",issuerExchange x⟩
  | .secUS_1035 x => ⟨"US:1035",insuranceExchange x⟩
  | .secUS_1036 x => ⟨"US:1036",shareholderExchange x⟩
  | .secUS_1037 x => ⟨"US:1037",governmentExchange x⟩
  | .secUS_1052 x => ⟨"US:1052",basisByAct false x⟩

def transferEventsRule := readPlan transferUnderAct
theorem transferEvents_cases (k : String) (x : TransferEvents) (v : Judgments Effect) :
    resolve (transferEventsRule k) x = some v ↔ permits (transferEventsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
