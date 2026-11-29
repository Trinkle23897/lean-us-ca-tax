import TaxLaw.CorporatePartnerTax
import TaxLaw.PublicPartnership
namespace TaxLaw.ConstructionLaw
open Lean
inductive Adoption where
 | codeAt2025 | federal | californiaPersonal | californiaCorporate
 deriving Repr,DecidableEq,ToJson,FromJson

/-- P.L. 119-21 §70524(b) and FTB's account of the distinct
    conformity rules. A current or future state change requires a
    new determination. The old text is separately enrolled. -/
def changes (j : Adoption) (year : Nat) :=
 year≥2026 && (j == .federal || j == .californiaPersonal)
inductive Additional where
 | moveOrStoreFuelKOrSAF | moveOrStoreHydrogen
 | powerOrCO2at45Q (qualifiesWithoutStartDeadline : Bool) (qualified total : Nat)
 | electricity45J
 | electricityOrThermal45c1DorH (exclusive : Bool)
 | operation48a3AiiiOrViiNoStartDeadline
 deriving Repr,DecidableEq,ToJson,FromJson
def possible : Additional → Bool
 | .powerOrCO2at45Q _ q n => 0 < n && q≤n
 | _ => true
def newEnergy : Additional → Bool
 | .powerOrCO2at45Q h q n => h && 2*q≥n
 | .electricityOrThermal45c1DorH b => b
 | _ => true
def addition (j : Adoption) (p : Nat × Additional) : Option Bool :=
 if p.1 < 2025 || !possible p.2 then none else some (changes j p.1 && newEnergy p.2)
theorem income_from_energy (j : Adoption) (p : Nat × Additional) (v : Bool) :
  addition j p=some v ↔ p.1≥2025 ∧ possible p.2 ∧
    (v=true ↔ (j=.federal ∨ j=.californiaPersonal) ∧ p.1≥2026 ∧
      (p.2∈[.moveOrStoreFuelKOrSAF,.moveOrStoreHydrogen,.electricity45J,
           .electricityOrThermal45c1DorH true,.operation48a3AiiiOrViiNoStartDeadline] ∨
       ∃ q n, p.2=.powerOrCO2at45Q true q n ∧ 50*n≤100*q)) := by
  cases v <;>cases k:p.2 <;>simp [addition,k,changes,newEnergy,possible] <;>grind

/-- The source income of an asset held for production must itself
    meet §7704(d)(1)(A) through (E) for the additional (F) route. -/
inductive TradeYield where
 | interest (financialOrInsurance excluded856f : Bool)
 | dividend | rent856dModified | realPropertyGain
 | industrialCO2
 | listedResourceOperation (depletable611 outside613b7AB : Bool)
 | moveOrStoreFuelBCDEAlcoholOrBiodiesel
 | newRouteOnly (typeOf : Additional)
 | otherwise
 deriving Repr,DecidableEq,ToJson,FromJson
def passiveType (j : Adoption) (year : Nat) : TradeYield → Bool
 | .interest a b => Conform.qualifyingType year (.interest a b)
 | .listedResourceOperation d e => d && e
 | .newRouteOnly a => changes j year && newEnergy a
 | .otherwise => false
 | _ => true
def establishedType : TradeYield → Bool
 | .newRouteOnly a => possible a
 | _ => true
inductive Item7704 where
 | produced (kind : TradeYield)
 | gainOnCapitalOr1231bInvestment (heldFor : TradeYield)
 | ordinaryCourseRealSale (inventoryCost : Nat)
 | eligibleCommodityOrContract (describedPartnershipNotInventory : Bool)
 | qualified851b2AOr856c2
 | other
 deriving Repr,DecidableEq,ToJson,FromJson
def qualifiesAs (j : Adoption) (year : Nat) : Item7704 → Bool
 | .produced k | .gainOnCapitalOr1231bInvestment k => passiveType j year k
 | .ordinaryCourseRealSale _ | .qualified851b2AOr856c2 => true
 | .eligibleCommodityOrContract b => b
 | .other => false
def validCategory : Item7704 → Bool
 | .produced k | .gainOnCapitalOr1231bInvestment k => establishedType k
 | _ => true
theorem two_conformities (y : Nat) (i : Item7704) :
 qualifiesAs .californiaPersonal y i=qualifiesAs .federal y i ∧
 qualifiesAs .californiaCorporate y i=qualifiesAs .codeAt2025 y i ∧
 (y=2025 → qualifiesAs .federal y i=qualifiesAs .codeAt2025 y i) := by
 have k (b : TradeYield) : passiveType .californiaPersonal y b=passiveType .federal y b ∧
     passiveType .californiaCorporate y b=passiveType .codeAt2025 y b ∧
     (y=2025 → passiveType .federal y b=passiveType .codeAt2025 y b) := by
       cases b <;> simp [passiveType,changes];grind
 cases i <;>simp only [qualifiesAs] <;> grind
end TaxLaw.ConstructionLaw
