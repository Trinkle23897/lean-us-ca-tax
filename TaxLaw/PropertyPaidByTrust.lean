import TaxLaw.DistributionsAfterYearEnd
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Gift)
deriving instance Repr, ToJson, FromJson for Gift

def NotATier (g : Gift) :=
  g.previouslyIncluded ∨ g.qualifying642c ∨
    (g.fixedAmountOrAsset ∧ ¬g.onlyFromIncome ∧ g.installments ∈ [1,2,3])

theorem three_installments (g : Gift) (v : Bool) :
    some (TrustIncome.noDistribution g)=some v ↔ (v ↔ NotATier g) := by
  cases v <;> simp [NotATier,TrustIncome.noDistribution] <;> grind

/-- Property other than cash. Gain or loss recognition is determined
    under the actual-distribution or deemed-sale rules, as applicable.
    In particular a related-party loss may be disallowed. -/
structure PropertyToRecipient where
  adjustedBasis : Nat
  fairMarketValue : Nat
  gainLossActual : Int
  gainLossIfSold : Int
  electionAllForYear : Bool
  revokeRequested : Bool
  secretaryConsents : Bool
  excluded663a : Gift
  deriving Repr, ToJson, FromJson

structure InKind where
  deemedSold : Bool
  recognized : Int
  recipientBasis : Nat
  amountForTierTwo : Nat
  deriving Repr, ToJson, DecidableEq

def selectedSale (p : PropertyToRecipient) :=
  p.electionAllForYear && !(p.revokeRequested && p.secretaryConsents)

def afterProperty (x : PropertyToRecipient) : Option (Option InKind) :=
  if TrustIncome.noDistribution x.excluded663a then some none else
    let sale := selectedSale x
    let recognized := if sale then x.gainLossIfSold else x.gainLossActual
    let basis := x.adjustedBasis + recognized
    if basis<0 then none else
    some (some ⟨sale,recognized,basis.toNat,
                if sale then x.fairMarketValue else min x.fairMarketValue basis.toNat⟩)

def PropertyBasis (p : PropertyToRecipient) (v : InKind) :=
  (v.deemedSold ↔ p.electionAllForYear ∧ (¬p.revokeRequested ∨ ¬p.secretaryConsents)) ∧
  (v.deemedSold → v.recognized=p.gainLossIfSold ∧ v.amountForTierTwo=p.fairMarketValue) ∧
  (¬v.deemedSold → v.recognized=p.gainLossActual ∧ v.amountForTierTwo=min v.recipientBasis p.fairMarketValue) ∧
  (v.recipientBasis:Int)-p.adjustedBasis=v.recognized

theorem after_gain_recognition (p : PropertyToRecipient) (v : Option InKind) :
   afterProperty p=some v ↔ (NotATier p.excluded663a ∧ v=none) ∨
        (¬NotATier p.excluded663a ∧ ∃ s, v=some s ∧ PropertyBasis p s) := by
  have excluded := (three_installments p.excluded663a (TrustIncome.noDistribution _)).mp rfl
  have picked : selectedSale p ↔ p.electionAllForYear ∧ (¬p.revokeRequested ∨ ¬p.secretaryConsents) := by
    simp [selectedSale]
  cases v
  · simp [afterProperty,←excluded]
  · rename_i v
    cases v
    cases b:selectedSale p <;>
      simp [afterProperty,PropertyBasis,←excluded,b] <;> grind

def distributedAsset (consent : Bool) : PropertyToRecipient :=
  ⟨25000,42000,0,17000,true,true,consent,⟨true,false,4,false,false⟩⟩
end TaxLaw.FiduciaryLaw
