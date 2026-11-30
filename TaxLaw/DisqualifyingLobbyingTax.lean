import TaxLaw.CharityLobbyingElections
namespace TaxLaw.EntityIncomeLaw
open Lean
structure ManagerConsent where
   manager4955f2 : Bool
   agreedKnowingLikelyLoss : Bool
   willful : Bool
   reasonableCause : Bool
   deriving Repr,ToJson,FromJson

def liableApproval (x : ManagerConsent) :=
   x.manager4955f2 && x.agreedKnowingLikelyLoss && (x.willful || !x.reasonableCause)

structure AdvocacyPayments where
    previouslyExemptOrDeterminedCharitable : Bool
    lostCharityBecauseOfLobbyingThisYear : Bool
    election501h : Bool
    disqualified501h5 : Bool
    privateFoundation : Bool
    expendituresWithSameApprovals : Nat
    distinctManagers : List ManagerConsent
    deriving Repr,ToJson,FromJson
def beforeExceptions (x : AdvocacyPayments) :=
    x.previouslyExemptOrDeterminedCharitable && x.lostCharityBecauseOfLobbyingThisYear
def except4912 (x : AdvocacyPayments) :=
    x.election501h || x.disqualified501h5 || x.privateFoundation

/-- Each batch contains expenditures approved by the same people.
    The common manager amount is collected only once. -/
structure LobbyLevy where
    organizationCents : Nat
    separateManagerTaxCents : Nat
    liable : List Bool
    jointAndSeveral : Bool
    deriving Repr,ToJson,DecidableEq

def levyWith (x : AdvocacyPayments) (applies : Bool) : LobbyLevy :=
    let amount := if applies then 5*x.expendituresWithSameApprovals else 0
    let managers := x.distinctManagers.map (fun m => liableApproval m && amount>0)
    let count := (managers.filter id).length
    ⟨amount,if count>0 then amount else 0,managers,count>1⟩

def levy4912 (x : AdvocacyPayments) := levyWith x (beforeExceptions x && !except4912 x)

theorem each_manager_and_common_tax (x : AdvocacyPayments) (v : LobbyLevy) :
   some (levy4912 x)=some v ↔
   v.organizationCents=(if beforeExceptions x ∧ ¬except4912 x
       then 5*x.expendituresWithSameApprovals else 0) ∧
   v.liable=x.distinctManagers.map (fun m => liableApproval m && v.organizationCents>0) ∧
   v.separateManagerTaxCents=(if (v.liable.filter id).length=0 then 0 else v.organizationCents) ∧
   (v.jointAndSeveral ↔ 2≤(v.liable.filter id).length) := by
   cases v; simp only [levy4912,levyWith,Option.some.injEq,LobbyLevy.mk.injEq,Bool.and_eq_true,Bool.not_eq_true']
   grind

theorem knowledge_and_reasonable_cause (x : ManagerConsent) :
   liableApproval x ↔ x.manager4955f2 ∧ x.agreedKnowingLikelyLoss ∧ ¬(¬x.willful ∧ x.reasonableCause) := by
    simp [liableApproval];grind

def threeApprovals (election : Bool) : AdvocacyPayments :=
    ⟨true,true,election,false,false,14200,
     [⟨true,true,true,true⟩,⟨true,true,false,false⟩,⟨true,true,false,true⟩]⟩
end TaxLaw.EntityIncomeLaw
