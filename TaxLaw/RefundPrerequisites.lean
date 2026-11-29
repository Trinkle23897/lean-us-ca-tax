import TaxLaw.WrittenGrounds
namespace TaxLaw.LiteralLaw
open Lean
inductive ClaimRoute where
  | general | articleAt (first : Nat) | articleOne | chapter | insurance | eitherArticle | other
  deriving DecidableEq,Repr,ToJson,FromJson
def ClaimRoute.text : ClaimRoute → String
  | .general => "duly filed"
  | .articleAt first => "duly filed pursuant to Article 1 (commencing with Section " ++ toString first ++ ")"
  | .articleOne => "duly filed pursuant to Article 1 of this chapter"
  | .chapter => "filed in accordance with this chapter"
  | .insurance => "duly filed in accordance with Article 2 of Chapter 7 of this part"
  | .eitherArticle => "duly filed under Article 1 or 2 of this chapter"
  | .other => ""

inductive Demand where
  | determined | assessed | collectedOrPaid
  deriving DecidableEq,Repr,ToJson,FromJson
def Demand.text : Demand → String
  | .determined => "alleged to have been erroneously or illegally determined or collected"
  | .assessed => "alleged to have been erroneously or illegally assessed or collected"
  | .collectedOrPaid => "collected or paid under this part"
structure PriorClaimLaw where
  demand : Demand
  filing : ClaimRoute
  deriving DecidableEq,Repr,ToJson,FromJson
def PriorClaimLaw.text (w : PriorClaimLaw) := [
  "No suit or proceeding shall be maintained in any court for the recovery of any amount " ++ w.demand.text ++
  " unless a claim for refund or credit has been " ++ w.filing.text ++ "."]
structure CourtRecovery where
  maintainingInCourtForRecovery : Bool
  collectedOrPaidUnderPart : Bool
  allegedErroneousOrIllegalCollection : Bool
  allegedErroneousOrIllegalDetermination : Bool
  allegedErroneousOrIllegalAssessment : Bool
  refundOrCreditDulyFiled : Bool
  verifiedRoutes : List ClaimRoute
  deriving Repr,ToJson,FromJson
def targets (d : Demand) (x : CourtRecovery) : Bool :=
  match d with
  | .determined => x.allegedErroneousOrIllegalCollection || x.allegedErroneousOrIllegalDetermination
  | .assessed => x.allegedErroneousOrIllegalCollection || x.allegedErroneousOrIllegalAssessment
  | .collectedOrPaid => x.collectedOrPaidUnderPart
def validRoute (a : ClaimRoute) (x : CourtRecovery) :=
  x.refundOrCreditDulyFiled && (a == .general || x.verifiedRoutes.contains a)
inductive Restriction where
  | outOfScope | barred | noBarHere
  deriving Repr,DecidableEq,ToJson
def testBar (scope barred : Bool) : Restriction :=
  if !scope then .outOfScope else if barred then .barred else .noBarHere
def BarRule (scope barred : Prop) : Restriction → Prop
  | .barred => scope ∧ barred
  | .noBarHere => scope ∧ ¬barred
  | .outOfScope => ¬scope
theorem restriction (s b : Bool) (z : Restriction) :
    testBar s b = z ↔ BarRule s b z := by cases s <;> cases b <;> cases z <;> simp [testBar,BarRule]

def priorBar (w : PriorClaimLaw) (x : CourtRecovery) :=
  testBar (x.maintainingInCourtForRecovery && targets w.demand x) (!validRoute w.filing x)
def PriorBasis (w : PriorClaimLaw) (x : CourtRecovery) :=
  BarRule (x.maintainingInCourtForRecovery ∧ targets w.demand x)
    (¬x.refundOrCreditDulyFiled ∨ (w.filing ≠ .general ∧ w.filing ∉ x.verifiedRoutes))
theorem refund_prerequisite (w : PriorClaimLaw) (x : CourtRecovery) (z : Restriction) :
    priorBar w x = z ↔ PriorBasis w x z := by
  rw [priorBar,restriction];cases z <;> simp [BarRule,PriorBasis,validRoute] <;> grind
def priorReading (w : PriorClaimLaw) : Reading CourtRecovery Restriction :=
  ⟨w.text,fun x => some (priorBar w x),PriorBasis w,by simp [refund_prerequisite]⟩
end TaxLaw.LiteralLaw
