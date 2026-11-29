import TaxLaw.AlterationServices
namespace TaxLaw.GoodsLaw
open Lean
open California (Date)
-- One otherwise qualified itinerant vendor. Amounts across
-- eligible sales/payments in the specified window only, in cents.
structure Veteran where
    met6018point3WhenSelling : Bool
    paidToBoard : Date
    amountsAllInWindowNoCustomerReimbursement : Bool
    coveredSalesUseConstitution35OrLocalAndDistrictTaxes : Nat
    paidAssociatedInterestAndPenalties : Nat
    previouslyRecoveredByAnyMeans : Nat
    writtenCompliantClaimWithProof : Date
    otherCompleteApprovedClaimsCents : Nat
    deriving Repr,ToJson,FromJson
def eligibleV (x : Veteran) :=
    x.met6018point3WhenSelling && x.amountsAllInWindowNoCustomerReimbursement &&
     20020401 ≤ x.paidToBoard.stamp && x.paidToBoard.stamp < 20100401 &&
     x.writtenCompliantClaimWithProof.stamp < 20160101
def reimbursement (x : Veteran) :=
    x.coveredSalesUseConstitution35OrLocalAndDistrictTaxes+x.paidAssociatedInterestAndPenalties-
          x.previouslyRecoveredByAnyMeans
def appropriation := 5000000
structure Repay where
    numeratorCents : Nat
    denominator : Nat
    interest : Nat
    onNotificationRestoreGeneralFund : Nat
    certifyToControllerBy : Date
    reportNamesAndAmountsToCommitteesBy : Date
    reportDutyInoperative : Date
    deriving Repr,DecidableEq,ToJson
def allocation (claim total : Nat) : Repay :=
   let exceed := total > appropriation
   ⟨if exceed then claim*appropriation else claim,if exceed then total else 1,
      0,appropriation-total,⟨2016,3,1⟩,⟨2016,5,1⟩,⟨2020,5,1⟩⟩
theorem rationed (claim total : Nat) (small : claim ≤ total) :
    let p := allocation claim total
    p.denominator > 0 ∧ p.numeratorCents ≤ p.denominator*5000000 ∧ p.numeratorCents ≤ p.denominator*claim ∧
       p.numeratorCents*total = p.denominator*claim*min 5000000 total ∧
       p.onNotificationRestoreGeneralFund + min 5000000 total = 5000000 ∧ p.interest = 0 := by
   unfold allocation appropriation
   by_cases h : 5000000 < total
   · have le := Nat.mul_le_mul_left claim (Nat.le_of_lt h)
     have lim := Nat.mul_le_mul_right 5000000 small
     simp [h,Nat.min_eq_left (Nat.le_of_lt h)];grind
   · simp [h,Nat.min_eq_right (Nat.le_of_not_gt h)];grind
def datesV (x : Veteran) := x.paidToBoard.valid && x.writtenCompliantClaimWithProof.valid &&
       x.paidToBoard.stamp ≤ x.writtenCompliantClaimWithProof.stamp
def allot (x : Veteran) : Option (Option Repay) :=
   if datesV x then some (if eligibleV x then
           some (allocation (reimbursement x) (x.otherCompleteApprovedClaimsCents+reimbursement x)) else none)
   else none
def VendorClaim (x : Veteran) (a : Option Repay) :=
   let accepted := x.met6018point3WhenSelling ∧ x.amountsAllInWindowNoCustomerReimbursement ∧
     x.writtenCompliantClaimWithProof.stamp < 20160101 ∧
     20020401 ≤ x.paidToBoard.stamp ∧ x.paidToBoard.stamp < 20100401
   datesV x ∧ ((¬accepted ∧ a = none) ∨ (accepted ∧ a =
    some (allocation (reimbursement x) (reimbursement x+x.otherCompleteApprovedClaimsCents))))
theorem final_day_for_veteran (x : Veteran) (v : Option Repay) :
  allot x = some v ↔ VendorClaim x v := by
  unfold allot VendorClaim eligibleV;grind
end TaxLaw.GoodsLaw
