import TaxLaw.EstateRateSchedule
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Kind Distribution Paid)

/- Net income for the regular interest examples below. Every other
    modification is included in the signed field in §643(a)'s ledger. -/
deriving instance Repr, ToJson, FromJson for TrustIncome.DNI

def NetForDistribution (x : TrustIncome.DNI) (n : Nat) :=
  let t := x.beforeDistributionAndExemption + x.excludedNetCapitalLoss +
           x.interestExemptNet+x.abroadAndOtherModifications
  let kept := x.allocatedCapitalGainRetained + x.extraordinaryRetainedExcludable
  (t ≤ kept ∧ n=0) ∨ (t>kept ∧ (n:Int)+kept=t)

theorem limit_by_positive_dni (x : TrustIncome.DNI) (n : Nat) :
    some (TrustIncome.disposable x)=some n ↔ NetForDistribution x n := by
  simp only [TrustIncome.disposable,NetForDistribution,Option.some.injEq]
  omega

def currentIncomeOnly (x : Distribution) :=
 ∃ d, x.kind=.trust true d ∧ ¬x.eligibleCharityTerms ∧ ¬x.distributedCorpus ∧ x.otherEligible=0

theorem qualifies_this_year (q : Distribution) (v : Bool) :
    some (TrustIncome.simple q)=some v ↔ (v ↔ currentIncomeOnly q) := by
  have eligible : TrustIncome.simple q ↔ currentIncomeOnly q := by
    cases k:q.kind <;> simp [TrustIncome.simple,currentIncomeOnly,k];grind
  cases v <;> simp [←eligible]

/-- No §642(c) allocation or specific assignment of classes. Same
    accounting and distribution periods. Values denote items that
    have survived §663(a). Amounts are rounded to whole dollars. -/
def shareToRecipient (simple : Bool) (q : Distribution) : Option Paid :=
  if TrustIncome.limit simple q then some (TrustIncome.pass q) else none

def PrincipalAfterCurrent (plain : Bool) (q : Distribution) (p : Paid) :=
  TrustIncome.separate q.kind ∧ (plain ↔ currentIncomeOnly q) ∧
  ¬q.eligibleCharityTerms ∧ q.exemptInDNI≤q.dni ∧
  p.requiredFirst=min q.dni q.requiredCurrent ∧
  p.requiredFirst+p.otherSecond = min q.dni (q.requiredCurrent+q.otherEligible) ∧
  p.exemptShare=DRD.ratio q.exemptInDNI q.dni (p.requiredFirst+p.otherSecond) ∧
  p.taxableK1+p.exemptShare = p.requiredFirst+p.otherSecond ∧
  p.taxableK1+p.exemptShare+p.notCarriedByDNI=q.requiredCurrent+q.otherEligible

theorem receivable_has_priority (plain : Bool) (q : Distribution) (p : Paid) :
    shareToRecipient plain q = some p ↔ PrincipalAfterCurrent plain q p := by
  have cls := (qualifies_this_year q (TrustIncome.simple q)).mp rfl
  have key : TrustIncome.limit plain q ↔
      TrustIncome.separate q.kind ∧ (plain ↔ currentIncomeOnly q) ∧
      ¬q.eligibleCharityTerms ∧ q.exemptInDNI≤q.dni := by
    cases plain <;> simp [TrustIncome.limit,←cls,and_assoc]
  by_cases h : TrustIncome.limit plain q
  · have ok := key.mp h
    have small (n) : DRD.ratio q.exemptInDNI q.dni n≤n :=
      share_bound ⟨_,_⟩ ok.2.2.2 n
    have b := small (min q.dni q.requiredCurrent+
                       min (q.dni - min q.dni q.requiredCurrent) q.otherEligible)
    cases p
    simp only [shareToRecipient,h,ite_true,Option.some.injEq,TrustIncome.pass,
      Paid.mk.injEq,Nat.min_eq_right b,PrincipalAfterCurrent]
    grind
  · simp [shareToRecipient,h,PrincipalAfterCurrent];grind

def sameDistribution (plain : Bool) :=
  if plain then TrustIncome.ledger TrustIncome.allCurrent
  else TrustIncome.ledger (TrustIncome.cashTrial 65)
end TaxLaw.FiduciaryLaw
