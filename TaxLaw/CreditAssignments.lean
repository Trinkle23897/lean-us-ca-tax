import TaxLaw.TemporaryProductionStages
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives (Assign Program)
open California (Date)
deriving instance Repr,ToJson,FromJson for Assign

structure Sale where
  originalQualifiedIssuer : Bool
  independent : Bool
  unrelatedBuyers : Nat
  reportedIdFaceAndPriceBeforeSale : Bool
  unsoldAndNeverClaimed : Nat
  proposed : Nat
  duplicateClaimed : Bool
  assessmentOpen : Bool
  deriving Repr,ToJson,FromJson

def independentSale (x : Sale) :=
   (x.originalQualifiedIssuer && x.independent && x.unrelatedBuyers==1 &&
    x.reportedIdFaceAndPriceBeforeSale && x.proposed≤x.unsoldAndNeverClaimed,
    x.duplicateClaimed && x.assessmentOpen)

theorem sale_and_disallowance (x : Sale) (v : Bool × Bool) :
    some (independentSale x)=some v ↔
    (v.1 ↔ x.originalQualifiedIssuer ∧ x.independent ∧ x.unrelatedBuyers=1 ∧
       x.reportedIdFaceAndPriceBeforeSale ∧ x.proposed≤x.unsoldAndNeverClaimed) ∧
    (v.2 ↔ x.duplicateClaimed ∧ x.assessmentOpen) := by
  obtain ⟨a,b⟩:=v
  simp only [independentSale,Option.some.injEq,Prod.mk.injEq]
  rw [Bool.eq_iff_iff (b:=a),Bool.eq_iff_iff (b:=b)]
  simp [and_assoc,iff_comm]

structure SingleLLC where
   program : Program
   assignedAndClaimed : Nat
   yearBegan : Date
   disregardedAndProperOwnerOrAffiliate : Bool
   timelyFiled : Bool
   assertedOnlyQualificationOrExcessObstacle : Bool
   deriving Repr,ToJson,FromJson

/-- The two specified grounds cannot defeat these assignments.
    Other limitations and amounts remain open. -/
def protectAssignment (x : SingleLLC) :=
   if x.yearBegan.valid then some (x.assertedOnlyQualificationOrExcessObstacle &&
       Incentives.smAssignment x.assignedAndClaimed x.yearBegan.stamp
         (x.disregardedAndProperOwnerOrAffiliate && x.timelyFiled) x.program)
   else none

theorem single_owner_override (x : SingleLLC) (v : Bool) :
   protectAssignment x=some v ↔ x.yearBegan.valid ∧
   (v ↔ x.disregardedAndProperOwnerOrAffiliate ∧ x.assignedAndClaimed>0 ∧ x.timelyFiled ∧
      x.yearBegan.stamp≤20250101 ∧ (x.program=.first ∨ x.program=.second ∨ x.program=.third) ∧
      x.assertedOnlyQualificationOrExcessObstacle) := by
   cases h : x.program <;> simp [protectAssignment,Incentives.smAssignment,h] <;> grind

structure AssignmentYear where
  amount : Assign
  originalReturnOfAssignor : Bool
  assignmentYearBegan : Date
  assigneeYearBegan : Date
  deriving Repr,ToJson,FromJson

structure AssignedAmount where
  remaining : Nat
  heldByAffiliate : Nat
  applicationYearReached : Bool
  mayRetransfer : Bool
  jointAndSeveralDisallowanceLiability : Bool
  deriving DecidableEq,Repr,ToJson

def transferYear (x : AssignmentYear) : Option AssignedAmount :=
  let a := x.amount
  if x.originalReturnOfAssignor && x.assignmentYearBegan.valid && x.assigneeYearBegan.valid &&
     x.assignmentYearBegan.stamp≥20080701 && x.assignmentYearBegan.stamp≥a.earnedTaxYear.stamp &&
     Incentives.transferable a then
       some ⟨(Incentives.transfer a).1,a.face,x.assigneeYearBegan.stamp≥20100101,false,true⟩
  else none

theorem credit_follows_assignee (x : AssignmentYear) (v : AssignedAmount) :
  transferYear x=some v ↔
    let a := x.amount
    x.originalReturnOfAssignor ∧ x.assignmentYearBegan.valid ∧ x.assigneeYearBegan.valid ∧
    x.assignmentYearBegan.stamp≥max 20080701 a.earnedTaxYear.stamp ∧
    a.earnedTaxYear.valid ∧ a.earnedTaxYear.stamp≤20251231 ∧ a.affiliateOriginalUnassigned ∧
    a.combinedEndAssignmentYear ∧
    (if a.earnedTaxYear.stamp<20080701 then a.validOnFirstYearAfterCutoff ∧ a.combinedJune2008
      else a.combinedEndFirstAllowedYear=true) ∧
    v.remaining+v.heldByAffiliate=a.available ∧ v.heldByAffiliate=a.face ∧
    (v.applicationYearReached ↔ 20100101≤x.assigneeYearBegan.stamp) ∧
    ¬v.mayRetransfer ∧ v.jointAndSeveralDisallowanceLiability := by
  cases v
  simp [transferYear,Incentives.transferable,Incentives.transfer];grind

def affiliated (yr : Nat) : AssignmentYear :=
   ⟨⟨⟨2007,1,1⟩,true,true,false,true,true,50000,16000⟩,true,⟨2009,1,1⟩,⟨yr,1,1⟩⟩
end TaxLaw.StateCreditLaw
