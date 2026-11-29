import TaxLaw.SocialMaintenanceTax
import TaxLaw.CommunityAllocation
namespace TaxLaw.ReceiptsLaw
open Lean
open OrdinaryBase
structure Apart where
 marriedAtAnyPoint : Bool
 noJointYearStartingOrEnding : Bool
 apartAllYear : Bool
 communityEarned911 : Bool
 applyRegulatoryTransferExceptions : Bool
 payments : List Transfer66
 deriving Repr,ToJson,FromJson
def conditions66 (x : Apart) :=
   apart66 x.marriedAtAnyPoint x.apartAllYear x.noJointYearStartingOrEnding x.communityEarned911
     x.payments x.applyRegulatoryTransferExceptions
def Separated (x : Apart) : Prop :=
  x.marriedAtAnyPoint ∧ x.noJointYearStartingOrEnding ∧ x.apartAllYear ∧ x.communityEarned911 ∧
   ∀ p ∈ x.payments, p.relevantEarnedIncomePaidDirectlyOrIndirectlyBeforeClose →
     x.applyRegulatoryTransferExceptions ∧ (p.solelyDischargeChildSupport ∨ p.deMinimisUnderRegulation)
theorem use_879 (x : Apart) (v : Bool) :
   some (conditions66 x) = some v ↔ (v = true ↔ Separated x) := by
  have h : conditions66 x ↔ Separated x := by
   simp [conditions66,Separated,apart66,Community.rule66a,transferred66]
   grind
  simp only [Option.some.injEq];grind

structure CommunityIncome where
  localLaw : CommunityLaw
  communityUnderLaw : Bool
  married7703a : Bool
  atLeastOneNRA : Bool
  election6013 : Bool
  marriage : Apart
  kind : DerivedFrom
  total : Int
  firstByLocalLaw : Int
  deriving Repr,ToJson,FromJson
def circumstances (x : CommunityIncome) : Circumstances :=
  ⟨x.localLaw,x.communityUnderLaw,x.married7703a,x.atLeastOneNRA,x.election6013,conditions66 x.marriage⟩
def splitItem (x : CommunityIncome) := allocated879 (circumstances x) x.kind x.total x.firstByLocalLaw
def Contrary (x : CommunityIncome) := x.localLaw ≠ .none ∧ x.communityUnderLaw ∧
   (Separated x.marriage ∨ (x.married7703a ∧ x.atLeastOneNRA ∧ ¬x.election6013))
def HowSplit (x : CommunityIncome) (n : Int) := match x.kind with
  | .personalServices911d2 b | .oneBusiness b | .partnershipOrdinary b | .separateProperty b =>
    (b ∧ n = x.total) ∨ (¬b ∧ n = 0)
  | .jointBusiness share => n = share
  | .residual => n = x.firstByLocalLaw
theorem by_earner_or_property (x : CommunityIncome) (p : Int × Int) :
    some (splitItem x) = some p ↔ p.1+p.2 = x.total ∧
      ((Contrary x ∧ HowSplit x p.1) ∨ (¬Contrary x ∧ p.1 = x.firstByLocalLaw)) := by
  have h : regulates (circumstances x) ↔ Contrary x := by
    have t := (use_879 x.marriage _).mp rfl
    simp [circumstances,regulates,Contrary];grind
  cases p
  cases k : x.kind <;> simp [splitItem,allocated879,HowSplit,k,firstShare,goesTo,h] <;> grind
def transfer66 (support : Bool) : Apart := ⟨true,true,true,true,true,[⟨true,support,false⟩]⟩
def wages66 (support : Bool) : CommunityIncome :=
  ⟨.state,true,true,false,false,transfer66 support,.personalServices911d2 true,84000,42000⟩
end TaxLaw.ReceiptsLaw
