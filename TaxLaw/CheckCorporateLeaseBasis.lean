import TaxLaw.CheckCorporateOccasional

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

inductive BuyerCapacity where
  | originalPurchaser | successor
  deriving DecidableEq, Repr, ToJson, FromJson

/-- Cost in a successor's hands is the predecessor's cost, never
    the consideration for the reorganization. Reg. 1660(c)(4)(B)
    also covers a transfer within a nonpermit activity. -/
structure LeaseChoice where
  capacity : BuyerCapacity
  acquisition : TransferredItem
  costToOriginalPurchaserCents : Nat
  taxPaidWhenOriginallyAcquired : Bool
  sameFormAsWhenOriginalPurchaserAcquired : Bool
  leasedProperty : Leases.TypeOfGoods
  privateVideoWithoutRights : Bool
  portableChemicalToilet : Bool
  firstLeaseByClaimingPerson : Bool
  choseOnTimelyReturnForFirstLeasePeriod : Bool
  deriving Repr, ToJson, FromJson

def directOrSuccessor (q : LeaseChoice) :=
  let t := q.acquisition
  match q.capacity with
  | .originalPurchaser => Leases.isolated (grounds t)
  | .successor =>
      (t.heldOrUsedInPermitActivityHereOrIfHere && intactTransfer .permit t) ||
        (t.otherBusinessProperty && intactTransfer .other t)

def QualifyingAcquisition (q : LeaseChoice) :=
  let t := q.acquisition
  (q.capacity = .originalPurchaser ∧ IsolatedSale t) ∨
  (q.capacity = .successor ∧ (PermitTransfer t ∨ t.otherBusinessProperty ∧ IntactAt .other t))

theorem successors_from_both_activities (q : LeaseChoice) :
    directOrSuccessor q ↔ QualifyingAcquisition q := by
  cases h : q.capacity <;>
    simp [directOrSuccessor,QualifyingAcquisition,PermitTransfer,Leases.isolated,IsolatedSale,h,
      grounds,←third_counted_sale,transfer_with_same_owners]

def canChoosePurchase (q : LeaseChoice) :=
  q.firstLeaseByClaimingPerson && !q.taxPaidWhenOriginallyAcquired &&
   !Leases.exceptType q.leasedProperty && q.leasedProperty != .motionPicture && !q.privateVideoWithoutRights && !q.portableChemicalToilet &&
   q.sameFormAsWhenOriginalPurchaserAcquired && directOrSuccessor q

def MayUseCost (q : LeaseChoice) :=
  QualifyingAcquisition q ∧ q.sameFormAsWhenOriginalPurchaserAcquired ∧
  ¬Leases.exceptType q.leasedProperty ∧ q.leasedProperty ≠ .motionPicture ∧ q.firstLeaseByClaimingPerson ∧
  ¬(q.taxPaidWhenOriginallyAcquired ∨ q.portableChemicalToilet ∨ q.privateVideoWithoutRights)

structure RentalElection where
  availableOnFirstLease : Bool
  useTaxBaseReplacingRentsCents : Option Nat
  deriving Repr, ToJson, DecidableEq

def replacingRents (q : LeaseChoice) : Option RentalElection :=
  if !usableInventory q.acquisition then none else
    some ⟨canChoosePurchase q,if canChoosePurchase q && q.choseOnTimelyReturnForFirstLeasePeriod
          then some q.costToOriginalPurchaserCents else none⟩

def Choice6094 (q : LeaseChoice) (v : RentalElection) :=
  usableInventory q.acquisition ∧ (v.availableOnFirstLease ↔ MayUseCost q) ∧
    ((v.useTaxBaseReplacingRentsCents = some q.costToOriginalPurchaserCents ∧
       v.availableOnFirstLease ∧ q.choseOnTimelyReturnForFirstLeasePeriod) ∨
     (v.useTaxBaseReplacingRentsCents = none ∧
       (¬v.availableOnFirstLease ∨ ¬q.choseOnTimelyReturnForFirstLeasePeriod)))

theorem predecessor_price_if_timely (q : LeaseChoice) (v : RentalElection) :
    replacingRents q = some v ↔ Choice6094 q v := by
  have allowed : canChoosePurchase q ↔ MayUseCost q := by
    simp [canChoosePurchase,MayUseCost,←successors_from_both_activities]
    grind
  rcases v with ⟨a,b⟩
  simp [replacingRents,Choice6094,←allowed]
  grind

def successorElection : LeaseChoice := ⟨.successor,initialTransfer,312500,false,true,.other,false,false,true,true⟩
def acquisitionChoice := established inventoryGap predecessor_price_if_timely successorElection

theorem defective_return_and_categorical_bar :
    replacingRents {successorElection with choseOnTimelyReturnForFirstLeasePeriod := false} =
       some ⟨true,none⟩ ∧
    replacingRents {successorElection with privateVideoWithoutRights := true} = some ⟨false,none⟩ ∧
    replacingRents successorElection = some ⟨true,some 312500⟩ := by decide +kernel

end TaxLaw.CheckCorporate
