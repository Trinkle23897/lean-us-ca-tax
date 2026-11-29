import TaxLaw.RetainedEstate
namespace TaxLaw.Succession
open Lean SourceReading

structure Survivor where
  enteredAfterMarch31931 : Bool
  survivalPayment : Bool
  lifeInsurance : Bool
  receivedOrRightForCoveredTerm : Bool
  totalPremium : Nat
  paidByDecedent : Nat
  employerBecauseEmployment : Nat
  value : Nat
  deriving Repr, ToJson, FromJson
def validAnnuity (v : Survivor) :=
  v.paidByDecedent+v.employerBecauseEmployment ≤ v.totalPremium && v.totalPremium > 0
def attributedValue (a : Survivor) :=
  if a.enteredAfterMarch31931 && a.survivalPayment && !a.lifeInsurance && a.receivedOrRightForCoveredTerm then
    DRD.ratio (a.paidByDecedent+a.employerBecauseEmployment) a.totalPremium a.value else 0
def annuities : Article "US:2039" := ⟨direct validAnnuity attributedValue⟩

-- Post-1976. Ordinary contribution test is used if the
-- special half rule is disallowed (including §2056(d)).
inductive Shared where
  | jointByGiftUnknownShares (tenantCount : Nat)
  | contributions (fullCost furnishedIndependentlyByOthers : Nat)
  deriving Repr, ToJson, FromJson
structure JointProperty where
  tenancyCovered : Bool
  marriedOnlyEntiretyOrSurvivorship : Bool
  qualifiedHalfNotDisallowed : Bool
  source : Shared
  now : Nat
  deriving Repr, ToJson, FromJson
def jointHalf (p : JointProperty) := p.marriedOnlyEntiretyOrSurvivorship && p.qualifiedHalfNotDisallowed
def otherwiseShared (p : JointProperty) :=
  match p.source with
  | .jointByGiftUnknownShares n => DRD.ratio 1 n p.now
  | .contributions cost others => DRD.ratio (cost-others) cost p.now
def shareable (p : JointProperty) :=
  p.tenancyCovered && (jointHalf p || match p.source with
    | .jointByGiftUnknownShares n => n ≥ 2
    | .contributions cost others => cost > 0 && others ≤ cost)
def valueJoint (p : JointProperty) :=
  if jointHalf p then DRD.ratio 1 2 p.now else otherwiseShared p
def joint : Article "US:2040" :=
  ⟨checked shareable jointHalf otherwiseShared (fun p => DRD.ratio 1 2 p.now) valueJoint
    (fun _ _ => rfl)⟩
theorem married_share (p : JointProperty) (h : jointHalf p) (o : Shared) :
    valueJoint {p with source := o} = valueJoint p := by
  simp only [jointHalf] at h; simp [valueJoint,jointHalf,h]

-- Test life-insurance reversion against *policy* value just
-- before death, then include the applicable *proceeds*.
structure LifePolicy where
  onDecedent : Bool
  toExecutor : Nat
  otherProceeds : Nat
  otherIncidentsAloneOrJoint : Bool
  reversionAtDeath : Nat
  policyValue : Nat
  rightsTransferredWithinThreeAndWouldQualify : Bool
  deriving Repr, ToJson, FromJson
def ownedPolicy (v : LifePolicy) :=
  v.otherIncidentsAloneOrJoint || 20*v.reversionAtDeath > v.policyValue
def lifeValue (v : LifePolicy) :=
  if v.onDecedent then v.toExecutor+(if ownedPolicy v then v.otherProceeds else 0) else 0
def viaPrior (v : LifePolicy) :=
  if v.onDecedent && !ownedPolicy v && v.rightsTransferredWithinThreeAndWouldQualify then v.otherProceeds else 0
def policies : Article "US:2042" := ⟨direct LifePolicy.onDecedent lifeValue⟩
theorem avoid_second_policy (v : LifePolicy) :
    lifeValue v+viaPrior v ≤ v.toExecutor+v.otherProceeds := by
  simp only [lifeValue,viaPrior]; grind
end TaxLaw.Succession
