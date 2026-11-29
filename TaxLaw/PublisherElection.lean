import TaxLaw.PublisherSites
namespace TaxLaw.Conditional
open Lean
open California

-- Separate election per trade and taxing jurisdiction. 'first'
-- is the first eligible receipts year (after 1960 in California).
structure Election where
  effective : Option Nat
  first : Nat
  filingIncludingExtensionsTimely : Bool
  secretaryOrFTBConsented : Bool
  consentedRevocationFrom : Option Nat
  immediateShortPermittedAndChosen : Bool
  maintainingPreStatuteMethod : Bool
  prescribedManner : Bool
  cashBasis : Bool
  deriving Repr, FromJson, ToJson

def canElect (ca : Bool) (e : Election) (y : Nat) :=
  !e.cashBasis && e.prescribedManner && (!ca || 1960 < y) &&
    (e.secretaryOrFTBConsented || (y == e.first && e.filingIncludingExtensionsTimely))

def election (ca : Bool) (e : Election) (atYear : Nat) :=
  e.effective.any (fun y => y ≤ atYear && canElect ca e y) &&
    e.consentedRevocationFrom.all (atYear < ·)

def coverage (ca : Bool) (e : Election) (received year : Nat) :=
  election ca e received && election ca e year && received ≤ year

theorem first_or_consent (ca : Bool) (e : Election) (start year : Nat)
    (h : e.effective = some start) (k : e.consentedRevocationFrom = none) :
    election ca e year ↔ start ≤ year ∧ e.cashBasis = false ∧ e.prescribedManner ∧
      (ca = false ∨ 1960 < start) ∧
      (e.secretaryOrFTBConsented ∨ (start = e.first ∧ e.filingIncludingExtensionsTimely)) := by
  simp [election,h,k,canElect]; grind

theorem other_years (ca : Bool) (e : Election) (t year : Nat) :
    (e.effective = none → election ca e year = false) ∧
    (e.consentedRevocationFrom = some t → t ≤ year → election ca e year = false) ∧
    (e.effective = some t → ∀ rec, rec < t → coverage ca e rec year = false) ∧
    (e.cashBasis → election ca e year = false) := by
  cases k : e.effective <;> cases h : e.consentedRevocationFrom <;>
    simp [election,coverage,canElect,k,h] <;> grind

-- The statutory "if and only if" presumes eligible prepaid
-- income, a qualifying taxpayer and an election covering that receipt.
-- §456(d)'s special catch-up for old dues is separate.
open Quoted
set_option maxRecDepth 20000

theorem subscription_if (ca : Bool) (e : Election) (received year : Nat) :
    interpret (.implication us455) (some true) (given (coverage ca e received year)) =
      determined (coverage ca e received year) ∧
    (coverage ca e received year ↔ election ca e received ∧ election ca e year ∧ received ≤ year) := by
  constructor
  · exact consequences us455 (by decide) _
  · simp [coverage]; grind

theorem membership_if (e : Election) (received year : Nat) :
    interpret (.implication us456) (some true) (given (coverage false e received year)) =
      determined (coverage false e received year) ∧
    (coverage false e received year → election false e received ∧ election false e year) := by
  constructor
  · exact consequences us456 (by decide) _
  · simp [coverage]; grind

theorem cash_us (e : Election) (year : Nat) :
    interpret (.implication noCashUS) (some true) (given e.cashBasis) = implied e.cashBasis ∧
      (e.cashBasis → election false e year = false) :=
  ⟨consequences noCashUS (by decide) _,(other_years false e year year).2.2.2⟩

theorem cash_ca (e : Election) (year : Nat) :
    interpret (.implication noCashCA) (some true) (given e.cashBasis) = implied e.cashBasis ∧
      (e.cashBasis → election true e year = false) :=
  ⟨consequences noCashCA (by decide) _,(other_years true e year year).2.2.2⟩
end TaxLaw.Conditional
