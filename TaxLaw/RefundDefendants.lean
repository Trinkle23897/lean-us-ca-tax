import TaxLaw.ResidenceChallenge
namespace TaxLaw.LiteralLaw
open Lean
inductive ReturnKind where
  | allegedlyIllegalOrErroneousTax | penaltyClaimedUnauthorized | allegedlyExcessiveOrWrongfulSum | other
  deriving DecidableEq,ToJson,FromJson,Repr
inductive Defendant where
  | unitedStates | currentOrFormerUSOfficerEmployeeOrRepresentative | other
  deriving DecidableEq,ToJson,FromJson,Repr
inductive Tribunal where | districtCourt | federalClaims | other
  deriving DecidableEq,ToJson,FromJson,Repr
structure USCase where
  kind : ReturnKind
  defendant : Defendant
  tribunal : Tribunal
  refundOrCreditDulyFiledWithSecretary : Bool
  paidUnderProtestOrDuress : Bool
  solelyImproperUnderF1 : Bool
  properServiceOnUnitedStates : Bool
  usRequestsTransfer : Bool
  refundOrCreditOfPenalty6700or6701 : Bool
  deriving Repr,ToJson,FromJson
def coveredSuit (x : USCase) := x.kind != .other
def officerSuit (x : USCase) :=
  coveredSuit x && x.defendant == .currentOrFormerUSOfficerEmployeeOrRepresentative
def repairable (x : USCase) := officerSuit x && x.tribunal == .districtCourt && x.solelyImproperUnderF1
structure USPartyOrders where
  barredUntilProperAdministrativeClaim : Bool
  unitedStatesOnlyDespite28usc2502and1502 : Bool
  defendantImproper : Bool
  treatUSAsPartyForResJudicataInRevenueCases : Bool
  orderJustAmendmentSubstitutingUSAsOfCommencementUponService : Bool
  substitutionConditionMet : Bool
  transferToProperDistrictOrDivisionRequired : Bool
  barredInCourtOfFederalClaims : Bool
  deriving Repr,DecidableEq,ToJson
def usOrders (x : USCase) : USPartyOrders :=
  ⟨coveredSuit x && !x.refundOrCreditDulyFiledWithSecretary,coveredSuit x,
    coveredSuit x && x.defendant != .unitedStates,officerSuit x,repairable x,
    repairable x && x.properServiceOnUnitedStates,repairable x && x.usRequestsTransfer,
    x.tribunal == .federalClaims && x.refundOrCreditOfPenalty6700or6701⟩

def PartyTerms (x : USCase) (o : USPartyOrders) :=
  (o.barredUntilProperAdministrativeClaim ↔ x.kind ≠ .other ∧ ¬x.refundOrCreditDulyFiledWithSecretary) ∧
  (o.unitedStatesOnlyDespite28usc2502and1502 ↔ x.kind ≠ .other) ∧
  (o.defendantImproper ↔ x.kind ≠ .other ∧ x.defendant ≠ .unitedStates) ∧
  (o.treatUSAsPartyForResJudicataInRevenueCases ↔
      x.kind ≠ .other ∧ x.defendant = .currentOrFormerUSOfficerEmployeeOrRepresentative) ∧
  (o.orderJustAmendmentSubstitutingUSAsOfCommencementUponService ↔
      officerSuit x ∧ x.tribunal = .districtCourt ∧ x.solelyImproperUnderF1) ∧
  (o.substitutionConditionMet ↔ repairable x ∧ x.properServiceOnUnitedStates) ∧
  (o.transferToProperDistrictOrDivisionRequired ↔ repairable x ∧ x.usRequestsTransfer) ∧
  (o.barredInCourtOfFederalClaims ↔ x.tribunal = .federalClaims ∧ x.refundOrCreditOfPenalty6700or6701)
theorem correct_orders (x : USCase) (o : USPartyOrders) : usOrders x = o ↔ PartyTerms x o := by
  have h : PartyTerms x (usOrders x) := by
    simp [usOrders,PartyTerms,coveredSuit,officerSuit,repairable,and_assoc]
  constructor
  · rintro rfl;exact h
  · intro hp
    simp only [PartyTerms] at *
    cases k : usOrders x;cases o;grind
theorem without_protest (x : USCase) (b : Bool) :
    usOrders {x with paidUnderProtestOrDuress:=b} = usOrders x := rfl
end TaxLaw.LiteralLaw
