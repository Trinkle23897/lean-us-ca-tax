import TaxLaw.UnrelatedBusinessCharity
import TaxLaw.DeferredWagesOnBothForms
namespace TaxLaw.FiduciaryLaw
open Lean
/-- Trust classification, source and the two UBTI bases are
    separate inputs. A charitable remainder trust with no UBTI
    still meets the classification test. -/
structure Unrelated where
  exemptBy17631 : Bool
  otherwiseInChapter9 : Bool
  qualifiedSection664Remainder : Bool
  federal512Base : Nat
  state23732Base : Nat
  deriving Repr, FromJson, ToJson

structure UnrelatedLevy where
  federal664Excise : Option Nat
  californiaExcise : Nat
  californiaRegular : Option Nat
  deriving DecidableEq, Repr, ToJson

/-- RTC §§17651,17755 in 2025. Other federal charges and
    California assessments are outside these particular levies. -/
def onExemptTrust (x : Unrelated) : UnrelatedLevy :=
  ⟨if x.qualifiedSection664Remainder then some x.federal512Base else none, 0,
   if x.qualifiedSection664Remainder || (x.exemptBy17631 && x.otherwiseInChapter9)
   then some (TrustIncome.trustUBTI x.state23732Base) else none⟩

def TaxableDespiteExemption (x : Unrelated) :=
  x.qualifiedSection664Remainder ∨ (x.exemptBy17631 ∧ x.otherwiseInChapter9)

theorem replaces_excise (x : Unrelated) (v : UnrelatedLevy) :
    some (onExemptTrust x)=some v ↔
      (x.qualifiedSection664Remainder → v.federal664Excise=some x.federal512Base) ∧
      (¬x.qualifiedSection664Remainder → v.federal664Excise=none) ∧
      v.californiaExcise=0 ∧
      (TaxableDespiteExemption x →
        v.californiaRegular=some (California.schedule (California.bands .single) x.state23732Base).toNat) ∧
      (¬TaxableDespiteExemption x → v.californiaRegular=none) := by
  cases v
  simp [onExemptTrust,TaxableDespiteExemption,TrustIncome.trustUBTI]
  grind

def onCharitableRemainder (t : TrustIncome.Remainder) :=
  onExemptTrust ⟨false,false,TrustIncome.qualifies t,t.usUBTI,t.californiaUBTI⟩

theorem agrees_with_annuity_return (t : TrustIncome.Remainder) (v : TrustIncome.RemainderResult)
    (ok : TrustIncome.distribute t = .ok v) :
    onCharitableRemainder t = ⟨some v.federalExcise,0,some v.californiaRegularUBTI⟩ := by
  unfold TrustIncome.distribute at ok
  split at ok
  · cases ok
  · rename_i good
    have crt : TrustIncome.qualifies t := by simp only [Bool.or_eq_true] at good; grind
    dsimp only at ok
    change Except.bind _ _ = .ok v at ok
    obtain ⟨_,_,joined⟩ := RetirementLaw.fromStep _ _ ok
    cases joined
    simp [onCharitableRemainder,onExemptTrust,crt]
end TaxLaw.FiduciaryLaw
