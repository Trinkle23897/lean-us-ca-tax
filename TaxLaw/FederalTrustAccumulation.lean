import TaxLaw.TrustIncomeBefore1963
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (CarryYear Prior Allocated)
deriving instance Repr, ToJson, FromJson for CarryYear
deriving instance Repr, ToJson, FromJson for Prior
deriving instance DecidableEq, Repr, ToJson, FromJson for Allocated

/-- §665(b)'s under-21 adjustment applies to the individual
    computation under §667 but not its multiple-trust test. -/
structure Accumulation where
  annualUNI : Nat
  grossDistribution : Nat
  forPartialTax : Nat
  deriving DecidableEq, Repr, ToJson

def deferredTrust (x : CarryYear) : Accumulation :=
  ⟨TrustIncome.unallocated x,
   TrustIncome.throwback {x with domesticPre21Excluded := 0}, TrustIncome.throwback x⟩

def ExceedsIncome (x : CarryYear) :=
   (x.foreignNow ∨ x.formerlyForeignNoException ∨ x.preMarch1984AggregationNotDisproved) ∧
   x.currentAccountingIncome < x.mandatory+x.discretionary

theorem separate_age_21_adjustment (x : CarryYear) (v : Accumulation) :
    some (deferredTrust x)=some v ↔
      v.annualUNI = x.currentDNI-(x.mandatory+x.discretionary+x.taxesOnDNI) ∧
      (ExceedsIncome x → v.grossDistribution=x.discretionary-(x.currentDNI-x.mandatory)) ∧
      (¬ExceedsIncome x → v.grossDistribution=0) ∧
      (x.foreignNow → v.forPartialTax=v.grossDistribution) ∧
      (¬x.foreignNow → v.forPartialTax=v.grossDistribution-x.domesticPre21Excluded) := by
  have e : TrustIncome.accumulates x ↔ ExceedsIncome x := by
    simp [TrustIncome.accumulates,ExceedsIncome,or_assoc]
  have same : TrustIncome.accumulates {x with domesticPre21Excluded := 0} =
      TrustIncome.accumulates x := rfl
  cases v
  simp only [deferredTrust, TrustIncome.unallocated, TrustIncome.throwback, same, ←e,
              Option.some.injEq, Accumulation.mk.injEq]
  grind

def oldDomestic : CarryYear :=
  ⟨10000,2000,16000,11000,600,false,false,true,2000⟩

/-- The age and tax amounts in Prior are eligible §665(e) years
    and US taxes net of §55; foreign taxes are separately credited. -/
def PerYear (requested : Nat) (p : Prior) (r : Allocated) :=
  r.yearAgo=p.age ∧ r.amount=min requested p.remainingUNI ∧
  (p.otherPriorTrustCountAt1000 ≥ 2 ∧ p.sameTrustPreviously+r.amount ≥ 1000 →
     r.usTaxes=0 ∧ r.overseasTaxes=0) ∧
  (p.otherPriorTrustCountAt1000 < 2 ∨ p.sameTrustPreviously+r.amount < 1000 →
     r.usTaxes=DRD.ratio r.amount p.remainingUNI p.usTaxesAttributable ∧
     r.overseasTaxes=DRD.ratio r.amount p.remainingUNI p.foreignTaxesAttributable)

theorem deemed_taxes_by_share (n : Nat) (p : Prior) (v : Allocated) :
    TrustIncome.forYear (min n p.remainingUNI) p = v ↔ PerYear n p v := by
  have zero (a b : Nat) : DRD.ratio 0 a b=0 := by
    by_cases h : a=0
    · simp [DRD.ratio,h]
    · have low : a/2<a := by omega
      simp [DRD.ratio,h,Nat.div_eq_of_lt low]
  cases v
  simp [PerYear, TrustIncome.forYear]
  grind
end TaxLaw.FiduciaryLaw
