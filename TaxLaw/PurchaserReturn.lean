import TaxLaw.UseWorksheet
import TaxLaw.SalesDuties
import TaxLaw.UseOnReturn
namespace TaxLaw.PurchaseTax
open Lean
open Returns

structure Cost where
  priceCents : Nat
  subjectThisYear : Bool
  vehicleVesselOrAircraftChapter3_5 : Bool
  paidToEngagedOrAuthorizedRetailer : Bool
  reasonablyBelievedRequiredAndPaid : Bool

def count (t : Cost) :=
  if t.subjectThisYear && !t.vehicleVesselOrAircraftChapter3_5 &&
    !t.paidToEngagedOrAuthorizedRetailer then t.priceCents else 0

def reported (t : Cost) := if t.reasonablyBelievedRequiredAndPaid then 0 else count t

-- Do not use reasonable belief to reduce the base under §6225(c)(4).
theorem paid_in_good_faith (t : Cost) (h : t.reasonablyBelievedRequiredAndPaid) :
    reported t = 0 ∧ count {t with reasonablyBelievedRequiredAndPaid := false} = count t := by
  simp [reported,h,count]

theorem outside_registration (t : Cost) (h : t.vehicleVesselOrAircraftChapter3_5) :
    count t = 0 ∧ reported t = 0 := by simp [reported,count,h]

def purchaser (year : Nat) (sellerPermit reg6226 directPay alreadyRegistered : Bool)
    (purchases : List Cost) (businessGross : Nat) : SalesAct.Purchaser :=
  ⟨year,sellerPermit || reg6226,directPay || alreadyRegistered,(purchases.map count).sum,
    businessGross,(purchases.map reported).sum⟩

theorem must_register (year : Nat) (seller register direct previous : Bool) (xs : List Cost) (gross : Nat)
    (since : 2024 ≤ year) :
    let p := purchaser year seller register direct previous xs gross
    (SalesAct.qualified p ↔ ¬seller ∧ ¬register ∧ ¬direct ∧ ¬previous ∧
      ((2024 ≤ year ∧ year ≤ 2028 ∧ 1000000 < (xs.map count).sum) ∨
       (2029 ≤ year ∧ 10000000 ≤ gross))) ∧
    (SalesAct.remit p).2 = (⟨year+1,4,15⟩,(xs.map reported).sum) := by
  simp [purchaser,SalesAct.remit,SalesAct.qualified,since]
  grind

inductive FiledUnder where
  | personal18501 | fiduciary18601 | partnership18633 | llc18633_5 | exempt23771 | other
  deriving DecidableEq

structure Eligibility where
  under : FiledUnder
  original : Bool
  returnYear : Nat
  payableYear : Nat
  taxablePurchaseYear : Nat
  obligatedToReport : Bool
  salesPermitOrRequiredRegistration : Bool
  purchase : PurchaseClass

def allowed (e : Eligibility) :=
  e.original && e.under != .other && e.returnYear ≥ 2010 &&
  e.payableYear == e.returnYear && e.taxablePurchaseYear == e.returnYear &&
  e.obligatedToReport && !e.salesPermitOrRequiredRegistration && e.purchase == .tangible

theorem election_authority (e : Eligibility) :
    allowed e ↔ e.original ∧ e.under ≠ .other ∧ 2010 ≤ e.returnYear ∧
    e.payableYear = e.returnYear ∧ e.taxablePurchaseYear = e.returnYear ∧
    e.obligatedToReport ∧ ¬e.salesPermitOrRequiredRegistration ∧ e.purchase = .tangible := by
  simp [allowed,and_assoc]

-- Use units of half dollars here. Preserve both halves exactly.
def splitElection (marriedSeparate half : Bool) (total : Nat) : Option (Nat × Nat) :=
  if !half then some (2*total,0) else if marriedSeparate then some (total,total) else none

theorem unbound_rest (s h : Bool) (t : Nat) :
    (splitElection s h t = none ↔ h ∧ ¬s) ∧
    (∀ v, splitElection s h t = some v → v.1+v.2 = 2*t ∧
      v.2 = if h then t else 0) := by
  cases s <;> cases h <;> simp [splitElection] <;> omega

structure Chosen where
  irrevocable : Bool
  returnUnderThisPart : Bool
  timely : Bool
  ordinaryInterestAndPenaltyRules : Bool
  refundChapter : Nat
  immunityForThisItem : Bool

-- Choice occurs by reporting. Being late or underpaying does
-- not make the election revocable.
def election (e : Eligibility) (reportedOnReturn allItemsRemittedInCompliance
    tableUsedFollowingInstructions : Bool) (x : Row) : Option Chosen :=
  if !allowed e || !reportedOnReturn then none else
    some ⟨true,true,allItemsRemittedInCompliance,true,7,
      e.returnYear ≥ 2011 && table tableUsedFollowingInstructions x⟩

theorem consequences (e : Eligibility) (reported timely tableUsed : Bool) (x : Row) :
    (election e reported timely tableUsed x = none ↔ ¬allowed e ∨ ¬reported) ∧
    (∀ r, election e reported timely tableUsed x = some r →
      r.irrevocable ∧ r.returnUnderThisPart ∧ r.timely = timely ∧
      r.ordinaryInterestAndPenaltyRules ∧ r.refundChapter = 7 ∧
      (r.immunityForThisItem ↔ 2011 ≤ e.returnYear ∧ tableUsed ∧
          ¬x.business ∧ x.tax.baseCents < 100000)) := by
  unfold election
  simp [table,and_assoc]; grind

def priority (returnYear purchaseYear payments useDue personalTax : Nat) :=
  if returnYear ≥ 2015 && purchaseYear ≥ 2015 then some (applyFirst payments useDue personalTax)
  else none

theorem priority_after (r y p u i : Nat) :
    (priority r y p u i = none ↔ r < 2015 ∨ y < 2015) ∧
    (2015 ≤ r → 2015 ≤ y → priority r y p u i = some (applyFirst p u i)) := by
  unfold priority; grind
end TaxLaw.PurchaseTax
