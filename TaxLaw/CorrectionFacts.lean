import TaxLaw.FarmAveraging
namespace TaxLaw.Elections
open Lean SourceReading
open California (Date)

inductive Finality where
  | courtFinal | closing7121 | refundAllowedOrOffsetNotice | deniedOrOffsetItem (suitTimeExpired timelySuit : Bool)
  | signedMitigationAgreement | pending
  deriving DecidableEq, Repr, ToJson, FromJson
def determined : Finality → Bool
  | .pending => false
  | .deniedOrOffsetItem expired filed => expired && !filed
  | _ => true
inductive Relationship where
  | same | spouses | grantorFiduciary | grantorBeneficiary | fiduciaryBeneficiaryOrHeir
  | decedentEstate | partners | affiliated1504 | unrelated
  deriving DecidableEq, Repr, ToJson, FromJson
def other1313 (p : Relationship) := p != .same && p != .unrelated
def determination : Article "US:1313" :=
  ⟨direct (fun _ : Finality × Relationship => true)
    (fun x => (determined x.1,other1313 x.2))⟩

inductive ErrorItem where
  | includedTwice | allowedTwice | doubleExclusion (reportedOrTaxPaid : Bool)
  | disallowanceBoth | correlativeTrust | correlativeRelatedCorporations
  | basis (acquiredTitleInTransactionAndChain priorOwnerAndGiftBasis qualifiesBasisError : Bool)
  | other
  deriving DecidableEq, Repr, ToJson, FromJson
def circumstance (r : Relationship) (differentYear : Bool) : ErrorItem → Bool
  | .includedTwice | .allowedTwice | .doubleExclusion _ | .disallowanceBoth =>
    (r == .same && differentYear) || other1313 r
  | .correlativeTrust => other1313 r
  | .correlativeRelatedCorporations => r == .affiliated1504
  | .basis a h b => (r == .same || a || h) && b
  | .other => false
structure Finding where
  kind : Finality
  atDate : Date
  error : ErrorItem
  inErrorYear : Relationship
  samePersonDifferentYear : Bool
  positionsAdoptedAgainstEarlierTreatment : Bool
  positionMaintainedByIRS : Bool
  positionMaintainedByTaxpayer : Bool
  openAtFirstSpecifiedWrittenAssertion : Bool
  relatedAtFirstPositionOrFinality : Bool
  otherwiseBarredAtDeterminationExcept7122 : Bool
  employmentTax : Bool
  deriving Repr, ToJson, FromJson
def described (p : Finding) := circumstance p.inErrorYear p.samePersonDifferentYear p.error
def statutoryErrors : Article "US:1312" := ⟨direct (fun p : Finding => determined p.kind) described⟩

-- An assessment ordinarily needs a position adopted from the
-- taxpayer, a credit or refund one adopted from the Secretary.
def openOriginally (p : Finding) :=
  p.error == .doubleExclusion false || p.error == .disallowanceBoth
def partyTest (p : Finding) (deficiency : Bool) :=
  let maintained := if deficiency then p.positionMaintainedByTaxpayer else p.positionMaintainedByIRS
  p.positionsAdoptedAgainstEarlierTreatment && maintained
def generalCorrection (p : Finding) (deficiency : Bool) :=
  !p.employmentTax && determined p.kind && described p && p.otherwiseBarredAtDeterminationExcept7122 &&
  (!deficiency || !other1313 p.inErrorYear || p.error == .doubleExclusion false || p.relatedAtFirstPositionOrFinality)
def requiredPosition (p : Finding) (deficiency : Bool) :=
  if openOriginally p then p.openAtFirstSpecifiedWrittenAssertion else partyTest p deficiency
def adjust (p : Finding) (deficiency : Bool) :=
  generalCorrection p deficiency && requiredPosition p deficiency
def mitigate : Article "US:1311" :=
  ⟨checked (fun t : Finding × Bool => generalCorrection t.1 t.2)
    (fun t => openOriginally t.1) (fun t => partyTest t.1 t.2)
    (fun t => t.1.openAtFirstSpecifiedWrittenAssertion)
    (fun t => requiredPosition t.1 t.2) (by intros; rfl)⟩
theorem initial_bar (p : Finding) (b : Bool) (e : openOriginally p)
    (bar : p.openAtFirstSpecifiedWrittenAssertion = false) : adjust p b = false := by
  simp [adjust,requiredPosition,e,bar]
theorem refunds_need_secretary (p : Finding) (e : openOriginally p = false) (yes : adjust p false) :
    p.positionMaintainedByIRS ∧ determined p.kind := by
  simp [adjust,generalCorrection,requiredPosition,partyTest,e] at yes; grind
end TaxLaw.Elections
