import TaxLaw.ReadingGroup
import TaxLaw.PartnerStepUp
namespace TaxLaw.PropertyPartnerLaw
open Lean
inductive Purpose where
  | transfer | distribution | distributeeBasis | retirement | laterSale
  deriving DecidableEq, Repr, FromJson, ToJson

/-- For the special assets the amount is the attributable gain on a
    hypothetical sale at current fair value, after applying the cited section.
    Goods and services may have been or be about to be supplied. -/
inductive Source where
  | noncapitalGoods | services | mining617 | disc995 | recaptured1245
  | foreign1248 | building1250 | farm1252 | franchise1253 | oilGasGeothermal1254
  | bond1278 | shortObligation1283 | other
  deriving DecidableEq, Repr, FromJson, ToJson

structure Claim where
  purpose : Purpose
  source : Source
  eligibleAmount : Nat
  previouslyIncludibleRights : Nat
  deriving Repr, FromJson, ToJson

def right (q : Claim) := q.source == .noncapitalGoods || q.source == .services
def extended (p : Purpose) := p == .distribution || p == .distributeeBasis || p == .transfer
def carveOut (ca : Bool) (q : Claim) :=
  ca && (q.source == .foreign1248 || q.source == .oilGasGeothermal1254)
def claim (ca : Bool) (q : Claim) : Nat :=
  if right q then q.eligibleAmount - q.previouslyIncludibleRights
  else if extended q.purpose && q.source != .other && !carveOut ca q then q.eligibleAmount
  else 0

theorem rights_and_recapture (ca : Bool) (q : Claim) (v : Nat) :
 some (claim ca q) = some v ↔
    (right q ∧ v = q.eligibleAmount-q.previouslyIncludibleRights) ∨
    (¬right q ∧ extended q.purpose ∧ q.source ≠ .other ∧ ¬carveOut ca q ∧ v=q.eligibleAmount) ∨
    (¬right q ∧ (¬extended q.purpose ∨ q.source=.other ∨ carveOut ca q) ∧ v=0) := by
  simp [claim]; grind

structure Inventory where
  partnership1221a1 : Bool
  partnershipNoncapitalAndNon1231 : Bool
  onlyUnderFormer1246 : Bool
  partner1221a1OrNoncapitalNon1231 : Bool
  deriving Repr, FromJson, ToJson

def byPartnership (r : Inventory) :=
  r.partnership1221a1 || r.partnershipNoncapitalAndNon1231

/-- The caption in RTC 17856 points to the pre-2004 §751(d)(3)
    (former §1246). PL 108-357 removed it and renumbered (4).
    Fail closed if disapplying the number and disapplying its former
    subject give different results. Former §1246 alone never suffices. -/
def bySubject (r : Inventory) := byPartnership r || r.partner1221a1OrNoncapitalNon1231
def classify (ca : Bool) (r : Inventory) :=
  if ca && (bySubject r != byPartnership r) then none else some (bySubject r)

theorem if_both_readings_agree (ca : Bool) (r : Inventory) (v : Bool) :
 classify ca r = some v ↔
     (v=true ↔ r.partnership1221a1 ∨ r.partnershipNoncapitalAndNon1231 ∨
        r.partner1221a1OrNoncapitalNon1231) ∧
     (ca → (v=true ↔ r.partnership1221a1 ∨ r.partnershipNoncapitalAndNon1231)) := by
  cases v <;> simp [classify,bySubject,byPartnership] <;> grind
theorem moved_paragraph (r : Inventory) :
    (classify true r = none ↔ ¬byPartnership r ∧ r.partner1221a1OrNoncapitalNon1231) ∧
    (∀ b, classify b {r with onlyUnderFormer1246 := !r.onlyUnderFormer1246}=classify b r) := by
  refine ⟨?_, fun _ => rfl⟩
  simp [classify,bySubject];grind

/-- Only property testing income inclusions from §1248(a) via §751(c).
    The two §1248(b) tax components and attribution have been determined. -/
structure ForeignLimit where
  individual : Bool
  qualifyingDeemedForeignSale : Bool
  longCapitalAsset : Bool
  attributableTax : Nat
  proRataDomesticLessForeignTax : Nat
  longTermTaxOnRemainingInclusion : Nat
  deriving Repr, FromJson, ToJson

def limit (ca : Bool) (q : ForeignLimit) : Nat :=
  if ca || !q.individual || !q.qualifyingDeemedForeignSale || !q.longCapitalAsset
  then q.attributableTax
  else min q.attributableTax (q.proRataDomesticLessForeignTax + q.longTermTaxOnRemainingInclusion)

theorem which_ceiling (ca : Bool) (q : ForeignLimit) (v : Nat) :
 some (limit ca q)=some v ↔
    v ≤ q.attributableTax ∧
    (¬ca ∧ q.individual ∧ q.qualifyingDeemedForeignSale ∧ q.longCapitalAsset →
      v = min q.attributableTax (q.proRataDomesticLessForeignTax+q.longTermTaxOnRemainingInclusion)) ∧
    (ca ∨ ¬q.individual ∨ ¬q.qualifyingDeemedForeignSale ∨ ¬q.longCapitalAsset → v=q.attributableTax) := by
 simp only [limit,Option.some.injEq];grind

def foreignExample : ForeignLimit := ⟨true,true,true,2000,420,980⟩
def disputed : Inventory := ⟨false,false,false,true⟩
def energy : Claim := ⟨.transfer,.oilGasGeothermal1254,4100,0⟩
end TaxLaw.PropertyPartnerLaw
