import TaxLaw.OrdinaryIssuer
namespace TaxLaw.EnterpriseLaw
open Lean
-- Taxable-year indices, not elapsed calendar years. A valid
-- election continues in an empty year. Consent to revoke is
-- different from consent to re-elect within the waiting period.
inductive History where
 | never | continuing | revoked (taxYearsBeginningAfterFirstRevocationYear : Nat)
 deriving Repr,ToJson,FromJson,DecidableEq
inductive Act where
 | unchanged | elect | revoke
 deriving Repr,ToJson,FromJson,DecidableEq
structure Election where
  history : History
  current : Act
  mannerAndTimePrescribed : Bool
  secretaryConsent : Bool
  deriving Repr,ToJson,FromJson
def waitOver (e : Election) := match e.history with
    | .revoked n => e.secretaryConsent || n ≥ 5
    | _ => true
def Electable (e : Election) (hasUnconnectedIncome : Bool) : Prop :=
   e.history ≠ .continuing ∧ e.current = .elect ∧ hasUnconnectedIncome ∧ e.mannerAndTimePrescribed ∧
     (∀ n, e.history = .revoked n → 5 ≤ n ∨ e.secretaryConsent)
def Revocable (e : Election) :=
    e.history = .continuing ∧ e.current = .revoke ∧ e.mannerAndTimePrescribed ∧ e.secretaryConsent
def On (e : Election) (hasIncome : Bool) :=
    (e.history = .continuing ∧ ¬Revocable e) ∨ Electable e hasIncome
def chosen (e : Election) (hasIncome : Bool) :=
    if e.history == .continuing then !(e.current == .revoke && e.mannerAndTimePrescribed && e.secretaryConsent)
    else e.current == .elect && hasIncome && e.mannerAndTimePrescribed && waitOver e
theorem persists_to_later_years (e : Election) (h : Bool) :
    chosen e h ↔ On e h := by
   cases v : e.history <;> simp [Electable,On,Revocable,chosen,waitOver,v,and_assoc] <;> grind
theorem fifth_taxable_year (n : Nat) :
   chosen ⟨.revoked n,.elect,true,false⟩ true ↔ 5 ≤ n := by simp [chosen,waitOver]
structure ForeignAssets where
   election : Election
   -- Only the residual items which would not already be ECI.
   -- Gross real estate and interests include 631(b)/(c) and
   -- natural deposits. Resolve 897 and source rules first.
   otherwiseNonECIUnitedStatesRealty : Nat
   nonportfolioUSObligationInterestNotAlreadyConnected : Nat
   createdInOrUnderLawOfPossession : Bool
   conductsBankingInPossession : Bool
   deriving Repr,ToJson,FromJson
def convertIncome (a : ForeignAssets) := chosen a.election (0 < a.otherwiseNonECIUnitedStatesRealty)
def reservedInterest (a : ForeignAssets) := a.createdInOrUnderLawOfPossession && a.conductsBankingInPossession
def specialECI (a : ForeignAssets) : Nat :=
    (if convertIncome a then a.otherwiseNonECIUnitedStatesRealty else 0) +
    (if reservedInterest a then a.nonportfolioUSObligationInterestNotAlreadyConnected else 0)
theorem all_or_nothing (a : ForeignAssets) (n : Nat) (b : Bool) :
   (convertIncome a = b ∧ specialECI a = n) ↔
     (b ↔ On a.election (decide (0 < a.otherwiseNonECIUnitedStatesRealty))) ∧
      n = (if b then a.otherwiseNonECIUnitedStatesRealty else 0) +
       (if a.createdInOrUnderLawOfPossession ∧ a.conductsBankingInPossession
        then a.nonportfolioUSObligationInterestNotAlreadyConnected else 0) := by
   simp only [specialECI,convertIncome,reservedInterest,Bool.and_eq_true,←persists_to_later_years];grind
end TaxLaw.EnterpriseLaw
