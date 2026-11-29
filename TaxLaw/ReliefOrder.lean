import TaxLaw.DischargedHome
namespace TaxLaw.ExclusionLaw
open Lean
open Cancellation
-- §108(a), (d)(1)-(3), (e)(1), (2), (5), (g). One discharge.
-- Liabilities and FMV are immediately before the cancellation.
def possibleDebt (ca company : Bool) (p : Facts) : Bool :=
 p.personalObligationOrSubjectProperty && p.year==2025 && (!ca || p.cCorporation == company) &&
 p.cancellation≤p.liabilitiesImmediatelyBefore && p.deductibleIfPaid≤p.cancellation

def accounts (ca company : Bool) (p : Facts) :=
 if possibleDebt ca company p then some (determine ca p) else none

def Ranked (ca : Bool) (p : Facts) (v : Outcome) : Prop :=
 let available:=p.cancellation-v.notSection108a
 v.notSection108a=min p.cancellation (other ca p+p.deductibleIfPaid) ∧
 (if p.courtGrantedOrPlanApproved ∧ p.title11CourtHasJurisdiction
 then v.bankruptcy=available ∧ v.qualifiedHome=0 ∧ v.insolvent=0 ∧ v.farm=0 ∧ v.businessReal=0
 else v.bankruptcy=0 ∧
   v.qualifiedHome=min available (home ca p) ∧
   v.insolvent=min (available-v.qualifiedHome) (p.liabilitiesImmediatelyBefore-p.assetsImmediatelyBefore) ∧
   v.farm=min (available-v.qualifiedHome-v.insolvent) (crop ca p) ∧
   v.businessReal=min (available-v.qualifiedHome-v.insolvent-v.farm) (real p)) ∧
 v.notSection108a+v.reducing+v.qualifiedHome+v.businessReal+v.taxable=p.cancellation
theorem every_dollar (ca : Bool) (p : Facts) : Ranked ca p (determine ca p) := by
 have clock : (p.courtGrantedOrPlanApproved ∧ p.title11CourtHasJurisdiction) ↔ court p := by
    simp [court,and_comm]
 have a : p.cancellation - potential ca p = min p.cancellation (other ca p+p.deductibleIfPaid) := by
    unfold potential; omega
 have b : p.cancellation - (p.cancellation - potential ca p)=potential ca p := by
    unfold potential; omega
 refine ⟨?_,?_,(all_dollars ca p).1⟩
 · unfold determine;split <;> exact a
 · simp only [clock]
   by_cases h : court p = true <;> simp [h,determine,ordinary,underCourt,insolvency,b]
theorem complete_priority (ca : Bool) (p : Facts) (v : Outcome) :
 determine ca p = v ↔ Ranked ca p v := by
 constructor
 · rintro rfl;exact every_dollar ca p
 · intro h
   have k:=every_dollar ca p
   generalize determine ca p = w at *
   unfold Ranked Outcome.reducing at h k
   cases w;cases v
   dsimp only at h k
   split at h <;> grind

theorem prepared_exclusion (ca company : Bool) (p : Facts) (v : Outcome) :
 accounts ca company p=some v ↔ possibleDebt ca company p ∧ Ranked ca p v := by
 simp [accounts,complete_priority]
theorem canceled_purchase_price (p : Facts) (s : p.purpose=.purchaseMoneySellerReduction)
 (ca : Bool) :
 (other ca p - p.deductibleIfPaid) =
 if ¬(p.title11CourtHasJurisdiction ∧ p.courtGrantedOrPlanApproved) ∧
     p.liabilitiesImmediatelyBefore≤p.assetsImmediatelyBefore
 then p.cancellation-p.deductibleIfPaid else 0 := by
 simp [other,court,insolvency,s]; grind

structure Reduction where
 excludedUnderBankruptcyInsolvencyOrFarm : Nat
 afterTaxAmountsAndOrderConfirmed : Bool
 after : Attributes
 deriving Repr,ToJson,FromJson
def losses (ca : Bool) (r : Reduction) :=
 let n:=r.excludedUnderBankruptcyInsolvencyOrFarm
 if !r.afterTaxAmountsAndOrderConfirmed || (r.after.passiveCredit != 0 && r.after.passiveLoss != 0) ||
    r.after.depreciableBasisElection>n then none else
 let record:=reduce ca n r.after
 some (record, if ca then some (proRata (creditUsed record) r.after.business) else none)

-- Sequential exhaustion, even across unlike units (credit vs loss).
def UsedFirst (state : Bool) (n : Nat) : List Bucket → Ledger → Prop
 | [], t => t=⟨n,[]⟩
 | b::bs, t => ∃ a r, t=⟨r.unusedExclusionUnits,a::r.reductions⟩ ∧
   a.opening=b ∧ a.denominator=denominator state b.category ∧
   a.consumed≤n ∧ a.consumed≤a.denominator*b.dollars ∧
   (a.consumed=n ∨ a.consumed=a.denominator*b.dollars) ∧
   UsedFirst state (n-a.consumed) bs r

theorem spends_in_order (ca : Bool) (amt : Nat) (bs : List Bucket) (v : Ledger) :
 walk ca amt bs=v ↔ UsedFirst ca amt bs v := by
 induction bs generalizing amt v with
 | nil => exact eq_comm
 | cons a tail ih =>
   unfold UsedFirst walk
   simp only [← ih]
   constructor
   · intro e
     let d:=denominator ca a.category
     let z:=min amt (d*a.dollars)
     exact ⟨⟨a,z,d⟩,walk ca (amt-z) tail,e.symm,rfl,rfl,by dsimp [z];omega,
           by dsimp [z];omega,by dsimp [z];omega,rfl⟩
   · rintro ⟨⟨b,z,d⟩,r,rfl,h,k,c,u,t,l⟩
     dsimp only at *
     have f : z=min amt (d*a.dollars) := by omega
     cases h;cases k;cases f;cases l;rfl

theorem ordered_accounts (ca : Bool) (p : Reduction) (v : Ledger × Option Allocation) :
 losses ca p=some v ↔ p.afterTaxAmountsAndOrderConfirmed ∧
 (p.after.passiveCredit=0 ∨ p.after.passiveLoss=0) ∧
 p.after.depreciableBasisElection ≤ p.excludedUnderBankruptcyInsolvencyOrFarm ∧
 UsedFirst ca (p.excludedUnderBankruptcyInsolvencyOrFarm*unit ca) (priority ca p.after) v.1 ∧
 v.2=(if ca then some (proRata (creditUsed v.1) p.after.business) else none) := by
 cases v
 simp [losses,← spends_in_order,reduce];grind
def bankruptDebt (corporate : Bool) : Facts :=
 { (limited 3000).ledger.debt with
   cCorporation:=corporate
   title11CourtHasJurisdiction:=true
   courtGrantedOrPlanApproved:=true }
def applyLosses : Reduction := ⟨3000,true,(limited 3000).ledger.ca.attributes⟩
end TaxLaw.ExclusionLaw
