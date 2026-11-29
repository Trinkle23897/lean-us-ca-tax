import TaxLaw.BusinessDeduction
import TaxLaw.Patronage
namespace TaxLaw.Growers
open Lean
open QBI

-- §199A(g)(4). §1381(a) exclusions are shared with Subchapter T.
structure Seller where
  farm521 : Bool
  cooperativeCorporation : Bool
  otherExempt : Bool
  mutualSavingsOrInsurance : Bool
  ruralElectricOrTelephone : Bool
  producesAgriculturalOrHorticultural : Bool
  marketsAgriculturalOrHorticultural : Bool
  deriving Repr, FromJson, ToJson

def entity (s : Seller) : Patron.Entity :=
  ⟨s.farm521,s.cooperativeCorporation,s.otherExempt,s.mutualSavingsOrInsurance,s.ruralElectricOrTelephone⟩
def specified (s : Seller) := Patron.federal (entity s) &&
  (s.producesAgriculturalOrHorticultural || s.marketsAgriculturalOrHorticultural)

theorem producer_or_marketer (s : Seller) :
    specified s ↔ Patron.federal (entity s) ∧
      (s.producesAgriculturalOrHorticultural ∨ s.marketsAgriculturalOrHorticultural) := by
  simp [specified]

-- A separate item after apportioning any embedded services. Safe harbor
-- denominator is COGS or, where absent, unadjusted depreciable basis.
structure Domestic where
  wholeOrSignificantUnderFacts : Bool
  mpgeDomesticDirectLaborOverhead : Nat
  costOrBasis : Nat
  deriving Repr, FromJson, ToJson

def produced (p : Domestic) :=
  p.wholeOrSignificantUnderFacts ||
    (0 < p.costOrBasis && p.costOrBasis ≤ 5*p.mpgeDomesticDirectLaborOverhead)

theorem safe_harbor (n : Nat) (pos : 0 < n) :
    produced ⟨false,n,5*n⟩ ∧ !produced ⟨false,n,5*n+1⟩ ∧ produced ⟨true,n,5*n+1⟩ := by
  simp [produced]; omega

inductive Disposal where
  | saleExchangeOther
  | leaseOrRent (ultimateUnrelatedSubletOrHeld : Bool)
  | license (reproduceForUnrelatedUltimateUser : Bool)
  deriving Repr, FromJson, ToJson

-- Single employer under §52(a),(b) disregarding §1563(b) or §414(m),(o).
def related (under52Ignoring1563b under414mOrO : Bool) :=
  under52Ignoring1563b || under414mOrO
def barred (r : Bool) : Disposal → Bool
  | .saleExchangeOther => false
  | .leaseOrRent outside | .license outside => r && !outside

theorem ultimate_user (a b x : Bool) :
    barred (related a b) .saleExchangeOther = false ∧
    (barred (related a b) (.license x) ↔ (a ∨ b) ∧ x = false) ∧
    (barred (related a b) (.leaseOrRent x) ↔ (a ∨ b) ∧ x = false) := by
  simp [barred,related]

structure Sale where
  receipts : Nat
  actualBusiness : Bool
  land : Bool
  agriculturalOrHorticultural : Bool
  disposal : Disposal
  under52Ignoring1563b : Bool
  under414mOrO : Bool
  bySeller : Domestic
  marketedForPatron : Bool
  byPatron : Domestic
  deriving Repr, FromJson, ToJson

def attributable (s : Seller) (t : Sale) := produced t.bySeller ||
  (s.marketsAgriculturalOrHorticultural && t.marketedForPatron && produced t.byPatron)
def gross (s : Seller) (t : Sale) :=
  if specified s && t.actualBusiness && !t.land && t.agriculturalOrHorticultural &&
    !barred (related t.under52Ignoring1563b t.under414mOrO) t.disposal && attributable s t
  then t.receipts else 0

theorem receipts_test (s : Seller) (t : Sale) :
    0 < gross s t ↔ 0 < t.receipts ∧ specified s ∧ t.actualBusiness ∧ t.land = false ∧
      t.agriculturalOrHorticultural ∧ barred (related t.under52Ignoring1563b t.under414mOrO) t.disposal = false ∧
      (produced t.bySeller ∨ (s.marketsAgriculturalOrHorticultural ∧ t.marketedForPatron ∧ produced t.byPatron)) := by
  simp [gross,attributable]; grind

-- §199A(g)(3)(C). Also for adjusted basis when the lease generates DPGR.
-- The export limitation applies to the INCREASE, not the starting basis.
def imported (basis entered : Nat) (exportedForManufacture : Option Nat) :=
  let rise := entered-basis
  basis + match exportedForManufacture with
    | none => rise
    | some v => min rise (entered-v)

theorem import_bounds (basis entered left : Nat) :
    imported basis entered none = max basis entered ∧
    basis ≤ imported basis entered (some left) ∧
    imported basis entered (some left) ≤ basis+(entered-left) ∧
    imported basis entered (some left) ≤ max basis entered := by
  simp only [imported]; omega
end TaxLaw.Growers
