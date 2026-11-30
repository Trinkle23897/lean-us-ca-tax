import TaxLaw.PartnershipContinuationRows

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive OwnerMovingStates where
  | sec17855 (facts : FirmPartner.Hot)
  | sec17859 (facts : Nat × Bool)
  | secUS_708 (facts : SuccessorTest)
  | sec17951 (facts : Situs.Gross)
  | sec17952_5 (facts : MembersLaw.Retired)
  | sec17955 (facts : MembersLaw.StockIncome)
  | sec18001 (facts : InterstateReturn)
  | sec18002 (facts : InterstateReturn)
  | sec18004 (facts : Reciprocal.Fiduciary)
  | sec18005 (facts : Reciprocal.Fiduciary)
  | sec18006 (facts : Reciprocal.Payment)
  deriving Repr, ToJson, FromJson

def stateOwnerDecision : OwnerMovingStates → Plan Effect
  | .sec17855 x => ⟨"17855",localReceivableRows x⟩
  | .sec17859 x => ⟨"17859",technicalRows x⟩
  | .secUS_708 x => ⟨"US:708",successorText x⟩
  | .sec17951 x => ⟨"17951",carriageRows x⟩
  | .sec17952_5 x => ⟨"17952.5",retirementSourcingRows x⟩
  | .sec17955 x => ⟨"17955",securitySourcingRows x⟩
  | .sec18001 x => ⟨"18001",residentShareRows x⟩
  | .sec18002 x => ⟨"18002",visitorShareRows x⟩
  | .sec18004 x => ⟨"18004",fiduciaryShareRows false x⟩
  | .sec18005 x => ⟨"18005",fiduciaryShareRows true x⟩
  | .sec18006 x => ⟨"18006",creditSharedRows x⟩

def sourceAndShareRule := readPlan stateOwnerDecision
theorem sourceAndShare_cases (k : String) (x : OwnerMovingStates) (v : Judgments Effect) :
    resolve (sourceAndShareRule k) x = some v ↔ permits (sourceAndShareRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
