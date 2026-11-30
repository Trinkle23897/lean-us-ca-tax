import TaxLaw.EndedFuelProduction
import TaxLaw.BusinessJointBooks

namespace TaxLaw.BusinessCreditsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution permits resolve prescribed_effect)

def withEarlierCredit (x : JointBusiness) (c : CreditLot) : JointBusiness :=
  let includeLot := fun (q : CreditSchedule) => {q with otherClaims := c :: q.otherClaims}
  match x with
  | .company a t q => .company a t (includeLot q)
  | .owner a t q => .owner a t (includeLot q)

def fuelBackRule (k : String) (q : JointBusiness × EarlierFuels) : Option (Resolution JointCreditResult) := do
  let lot ← match q.2 with
    | .alcoholOrigin a => bioCreditLot a
    | .aircraftBlend b => jetLot b
  guard (creditCitation lot.component == k)
  let r ← fileBusinessReturn (withEarlierCredit q.1 lot)
  return .onlyWhen true r r

theorem fuelBack_exact (k : String) (q : JointBusiness × EarlierFuels) (v : JointCreditResult) :
    resolve (fuelBackRule k) q = some v ↔ permits (fuelBackRule k) q v :=
  prescribed_effect _ _ _

def earlierProducer (air : Bool) : JointBusiness × EarlierFuels :=
  let books := JointBusiness.company Cases.company .standard ⟨[],[],[],true⟩
  (books,if air then .aircraftBlend (priorAirBlend 2024 50) else .alcoholOrigin (oldBio 2024))

set_option maxRecDepth 100000 in
theorem expired_claim_still_usable :
    (resolve (fuelBackRule "US:40") (earlierProducer false)).map
      (fun r => (r.business.used.specified,r.usNetTax)) = some (500,18644) ∧
    (resolve (fuelBackRule "US:40B") (earlierProducer true)).map
      (fun r => (r.business.used.ordinary,r.usNetTax)) = some (750,18394) := by decide +kernel
end TaxLaw.BusinessCreditsLaw
