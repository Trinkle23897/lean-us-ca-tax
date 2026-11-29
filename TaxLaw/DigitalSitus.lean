import TaxLaw.DigitalGoods
namespace TaxLaw.GoodsLaw
open Lean
open Shops (Addresses Product)
def Ranked (r : Addresses) (id : Nat) :=
  r.billing = some id ∨ (r.billing = none ∧
      (r.delivery = some id ∨ (r.delivery = none ∧
       (r.payment = some id ∨ (r.payment = none ∧ r.mail = some id)))))
theorem priority_of_record (r : Addresses) (n : Nat) :
    Shops.address r = some n ↔ Ranked r n := by
   cases a : r.billing <;> cases b : r.delivery <;> cases c : r.payment <;>
        simp [Shops.address,Ranked,a,b,c]
-- A missing address field certifies that there is no such current
-- in-state address (or, in the previous group, no most recent one).
def RemoteSite (p : Product) := SpecifiedDigital p ∧ ¬p.access.carriedOnPhysicalStorage
def Point (x : Shops.ProgramOrder) (n : Nat) :=
   let z := x.placeForNewLawIllustration
   (¬RemoteSite x.product ∧ z.physicalInCA = some n) ∨
     (RemoteSite x.product ∧ ((z.inPerson ∧ z.sellerLocationPermitRequired = some n) ∨
       (¬z.inPerson ∧ z.goodFaithRecords ∧
           ((z.providedAnyUponSale ∧ Ranked z.currentInCA n) ∨
           (¬z.providedAnyUponSale ∧ Ranked z.latestEarlierInCA n)))))
theorem tangible_or_address (x : Shops.ProgramOrder) (n : Nat) :
    Shops.site x.product x.placeForNewLawIllustration = some n ↔ Point x n := by
   simp only [Shops.site,Point,RemoteSite,←electronic_catalog,←priority_of_record];grind
structure Situated where
     inStateAtSale : Option Nat
     userHere : Option Nat
     presumedPriorIntent : Bool
     retailerReliefOnProofOfAddressEffort : Bool
     deriving Repr,ToJson,DecidableEq
structure PlaceItem where
     order : Shops.ProgramOrder
     reasonableEffortForFullCorrectBuyerAddressShownToDepartment : Bool
     deriving Repr,ToJson,FromJson
def decideSite (v : PlaceItem) : Option Situated :=
  let x := v.order
  if !inEdition true x.date then none else
   let y := x.placeForNewLawIllustration
   let whereAt := Shops.site x.product y
   let asDigital := Shops.digital x.product
   some ⟨whereAt, if asDigital then y.actualUserHere else none,
       Shops.evidence90 x.product y,
       asDigital && !x.product.access.carriedOnPhysicalStorage && whereAt.isNone &&
           v.reasonableEffortForFullCorrectBuyerAddressShownToDepartment⟩
def Sites (q : PlaceItem) (v : Situated) :=
    let x := q.order
    let y := x.placeForNewLawIllustration
    inEdition true x.date ∧ (∀ n, v.inStateAtSale = some n ↔ Point x n) ∧
    (v.userHere = if Shops.digital x.product then y.actualUserHere else none) ∧
     Identifies (v.inStateAtSale = none ∧ v.userHere.isSome ∧
       ∃ days, y.exercisedAfterDays = some days ∧ days ≤ 90) v.presumedPriorIntent ∧
     Identifies (RemoteSite x.product ∧ v.inStateAtSale = none ∧
          q.reasonableEffortForFullCorrectBuyerAddressShownToDepartment) v.retailerReliefOnProofOfAddressEffort
theorem remote_user_and_effort (x : PlaceItem) (r : Situated) :
     decideSite x = some r ↔ Sites x r := by
   have place := givesOption _ r.inStateAtSale _ (tangible_or_address x.order)
   simp only [Sites,←place,RemoteSite,←electronic_catalog,Identifies,decideSite,Option.some.injEq]
   cases r
   cases z : x.order.placeForNewLawIllustration.exercisedAfterDays <;>
    cases a : Shops.site x.order.product x.order.placeForNewLawIllustration <;>
    cases d : Shops.digital x.order.product <;>
       simp [Shops.evidence90,z,a,d] <;> grind
end TaxLaw.GoodsLaw
