import TaxLaw.FranchiseOfAClub
namespace TaxLaw.MembersLaw
open Lean
open FirmPartner
deriving instance Repr,ToJson,FromJson for FirmPartner.Purpose,FirmPartner.Venture
deriving instance Repr,ToJson for FirmPartner.Treatment
deriving instance ToJson,FromJson for FirmPartner.Kind
deriving instance Repr,ToJson,FromJson,DecidableEq for FirmPartner.Cost

def division (s : Venture) :=
  s.activeTrade ∧ s.twoSpousesOnlyAndEligibleForm ∧ s.jointReturnBothIndependentlyParticipateAndElect
def permission (s : Venture) :=
  s.purpose ≠ .other ∧ (s.purpose=.passiveInvestment → ¬s.activeTrade) ∧
    s.allElectAndSecretaryApproves ∧ s.incomeSeparable
def normal (s : Venture) := s.unincorporatedAndNotOtherEntity ∧ s.atLeastTwoOwners

theorem spouses_first (s : Venture) (v : Treatment) :
    some (classified s) = some v ↔
    (¬normal s → v=.differentEntity) ∧
    (normal s → division s → v=.divideAsSoleProprietors) ∧
    (normal s → ¬division s → permission s → v=.permittedExclusionWithinAuthorizedScope) ∧
    (normal s → ¬division s → ¬permission s → v=.partnership) := by
  unfold classified normal division permission
  simp only [Bool.not_eq_true',Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,Option.some.injEq]
  grind

def ordinaryPartner (s : Venture) : Option (Nat × Bool) :=
  if classified s == .partnership then some (0,true) else none
theorem tax_on_persons (s : Venture) (v : Nat × Bool) :
    ordinaryPartner s = some v ↔ normal s ∧ ¬division s ∧ ¬permission s ∧
    v.1=0 ∧ v.2=true := by
  have t := (spouses_first s _).mp rfl
  unfold ordinaryPartner;rcases v with ⟨n,b⟩;grind

structure AgreementChange where
  madeOn : California.Date
  unextendedDeadline : California.Date
  agreedUnanimously : Bool
  authorizedOtherAdoption : Bool
  deriving Repr,ToJson,FromJson
def modified (a : AgreementChange) :=
  if a.madeOn.valid && a.unextendedDeadline.valid then some
    (a.madeOn.stamp ≤ a.unextendedDeadline.stamp && (a.agreedUnanimously || a.authorizedOtherAdoption)) else none
theorem without_extensions (q : AgreementChange) (v : Bool) :
    modified q = some v ↔ q.madeOn.valid ∧ q.unextendedDeadline.valid ∧
      (v ↔ q.madeOn.stamp ≤ q.unextendedDeadline.stamp ∧ (q.agreedUnanimously ∨ q.authorizedOtherAdoption)) := by
  cases v <;> simp [modified] <;> grind

/-- The special rule treats distribution OF a partnership interest as
    an exchange for §§708,743 or a designated provision. Liquidation
    of the recipient's own entire interest is a distinct test. -/
structure Ends where
  member : Bool
  capitalMaterialAndThisIsACapitalInterest : Bool
  acquiredAsGift : Bool
  entireInterestEndedThroughOneOrMoreDistributions : Bool
  distributedAssetIsPartnershipInterest : Bool
  otherwiseTreatedAsExchange : Bool
  targetSection : Nat
  additionalProvisionDesignated : Bool
  regulationExceptsExchangeTreatment : Bool
  deriving Repr,ToJson,FromJson

def ownerTerms (q : Ends) :=
  (q.member,q.capitalMaterialAndThisIsACapitalInterest,q.entireInterestEndedThroughOneOrMoreDistributions,
    q.otherwiseTreatedAsExchange ||
      (q.distributedAssetIsPartnershipInterest && !q.regulationExceptsExchangeTreatment &&
        (q.targetSection == 708 || q.targetSection == 743 || q.additionalProvisionDesignated)))
theorem periods_and_property (q : Ends) (v : Bool × Bool × Bool × Bool) :
    some (ownerTerms q) = some v ↔ v.1=q.member ∧ v.2.1=q.capitalMaterialAndThisIsACapitalInterest ∧
      v.2.2.1=q.entireInterestEndedThroughOneOrMoreDistributions ∧
      (v.2.2.2 ↔ q.otherwiseTreatedAsExchange ∨
        (q.distributedAssetIsPartnershipInterest ∧ ¬q.regulationExceptsExchangeTreatment ∧
            (q.targetSection=708 ∨ q.targetSection=743 ∨ q.additionalProvisionDesignated))) := by
  rcases v with ⟨b,c,d,t⟩;cases t <;> simp [ownerTerms] <;> grind

def ordinaryFirm : Venture := ⟨true,true,.other,false,true,true,false,false⟩
def jointVenture : Venture := { ordinaryFirm with
  twoSpousesOnlyAndEligibleForm := true,jointReturnBothIndependentlyParticipateAndElect := true }

def bothSchedules (q : Venture × Nat × Int) : Option (Int × Int) :=
  if classified q.1 == .divideAsSoleProprietors && q.2.1 ≤ 10000 then
    let share := California.portion q.2.2 q.2.1
    some (share,q.2.2-share) else none
theorem spouse_amounts (q : Venture × Nat × Int) (v : Int × Int) :
    bothSchedules q = some v ↔ normal q.1 ∧ division q.1 ∧ q.2.1 ≤ 10000 ∧
      v.1 = California.portion q.2.2 q.2.1 ∧ v.1 + v.2 = q.2.2 := by
  have h := (spouses_first q.1 _).mp rfl
  rcases v with ⟨_,_⟩;simp [bothSchedules];grind
end TaxLaw.MembersLaw
