import TaxLaw.PublicCompanyOnBothReturns
import TaxLaw.BondAmortization
namespace TaxLaw.CompanyGroupLaw
open Lean
open DebtCost (Election Coupon CouponResult couponOK premium settle)
deriving instance Repr,ToJson,FromJson for Election

structure MarketBond where
   evidenceOfDebt : Bool
   stockInTrade : Bool
   includibleInInventory : Bool
   heldPrimarilyForCustomers : Bool
   deriving Repr,ToJson,FromJson

def investmentDebt (b : MarketBond) :=
   b.evidenceOfDebt && !b.stockInTrade && !b.includibleInInventory && !b.heldPrimarilyForCustomers

theorem investment_obligation (b : MarketBond) (v : Bool) :
   some (investmentDebt b)=some v ↔
    (v ↔ b.evidenceOfDebt ∧ ¬(b.stockInTrade ∨ b.includibleInInventory ∨ b.heldPrimarilyForCustomers)) := by
   rw [Option.some.injEq,Bool.eq_iff_iff];simp [investmentDebt,and_assoc,iff_comm]

/-- This election extends across the portfolio. Revocation year
    records the first permitted year after satisfaction of conditions. -/
def bondElection (e : Bool × Election) := e.1 && DebtCost.allLater e.2

theorem every_current_and_later (x : Bool × Election) (v : Bool) :
   some (bondElection x)=some v ↔ (v ↔ x.1 ∧ x.2.electedYear≤x.2.thisYear ∧
      x.2.taxableHeldAtStartOrSubsequentlyAcquired ∧
      ∀ y∈x.2.revocationWithConsentYear, x.2.thisYear<y) := by
   rw [Option.some.injEq,Bool.eq_iff_iff]
   cases r : x.2.revocationWithConsentYear <;> simp [bondElection,DebtCost.allLater,r] <;> grind

structure HeldPremium where
    classification : MarketBond
    taxableInThisJurisdiction : Bool
    regularNoncallableFixedWithNoRegulatoryOverride : Bool
    validElection : Bool
    election : Election
    adjustedCentsBeforePeriod : Nat
    conversionValueInThatBasis : Nat
    principal : Nat
    interest : Nat
    yieldExConversionTimesTenMillion : Nat
    deriving Repr,ToJson,FromJson

def underlyingBond (p : HeldPremium) : Coupon :=
    ⟨investmentDebt p.classification,p.adjustedCentsBeforePeriod-p.conversionValueInThatBasis,
      p.principal,p.interest,p.yieldExConversionTimesTenMillion,p.taxableInThisJurisdiction,
      bondElection (p.validElection,p.election)⟩

/-- Basis here, like yield, excludes conversion value. The second
    answer is the separate deduction on this payment in cents. -/
def holderPayment (p : HeldPremium) : Option (CouponResult × Nat) :=
    let x := underlyingBond p
    if p.regularNoncallableFixedWithNoRegulatoryOverride && couponOK x then some (settle x,0)
    else none

def paymentRule (p : HeldPremium) :=
    let x := underlyingBond p
    let a := if p.taxableInThisJurisdiction && !bondElection (p.validElection,p.election) then 0
     else min (p.interest-DebtCost.interestYield x)
        (p.adjustedCentsBeforePeriod-p.conversionValueInThatBasis-p.principal)
    let i := p.interest-a
    (CouponResult.mk (if p.taxableInThisJurisdiction then i else 0)
     (if p.taxableInThisJurisdiction then 0 else i) a
     (p.adjustedCentsBeforePeriod-p.conversionValueInThatBasis-a),0)

theorem coupon_allocation (p : HeldPremium) (v : CouponResult × Nat) :
    holderPayment p=some v ↔ p.regularNoncallableFixedWithNoRegulatoryOverride ∧
     couponOK (underlyingBond p) ∧ v=paymentRule p := by
    have eq : paymentRule p=(settle (underlyingBond p),0) := by
       simp [paymentRule,settle,premium,underlyingBond,DebtCost.remainingPremium,Nat.min_comm];grind
    simp [holderPayment,eq];grind

theorem holder_balances (p : HeldPremium) (s : CouponResult × Nat) (ok : holderPayment p=some s) :
   s.2=0 ∧ s.1.incomeCents+s.1.taxFreeCents+s.1.amortizedCents=p.interest ∧
   s.1.remainingBasisCents+s.1.amortizedCents+p.conversionValueInThatBasis=p.adjustedCentsBeforePeriod := by
   have j := (coupon_allocation ..).mp ok
   have size : p.conversionValueInThatBasis≤p.adjustedCentsBeforePeriod := by
      obtain ⟨_,h,_⟩ := j
      simp [couponOK,underlyingBond] at h
      omega
   simp [holderPayment,j.1,j.2.1] at ok
   subst s
   obtain ⟨a,b⟩ := DebtCost.two_ledgers (underlyingBond p)
   exact ⟨rfl,a,by dsimp only; rw [b]; exact Nat.sub_add_cancel size⟩

def premiumExample (taxable revoked : Bool) : HeldPremium :=
   ⟨⟨true,false,false,false⟩,taxable,true,true,⟨2024,2025,true,if revoked then some 2025 else none⟩,
     11050000,50000,10000000,1000000,807439⟩
end TaxLaw.CompanyGroupLaw
