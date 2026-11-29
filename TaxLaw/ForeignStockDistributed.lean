import TaxLaw.CFCGainAndProof
namespace TaxLaw.AssetCharacterLaw
open Lean
/-- Standalone §1248(e), (f) and (i) tests. Other income
    exclusions and regulatory exceptions must be applied first. -/
structure Distribution where
 coveredDomesticTenPercentHolder : Bool
 designatedDistribution : Bool
 regulatoryOverrideOrExclusion : Bool
 toDomesticCorporation : Bool
 periodCarries : Bool
 immediateOwnershipTest : Bool
 value : Nat
 basis : Nat
 establishedCoveredEarnings : Option Nat
 deriving Repr,ToJson,FromJson
def appliesToStock (q : Distribution) :=
 q.coveredDomesticTenPercentHolder && q.designatedDistribution && !q.regulatoryOverrideOrExclusion &&
   !(q.toDomesticCorporation && q.periodCarries && q.immediateOwnershipTest)
def transfer (q : Distribution) :=
 let n:=if appliesToStock q then min (q.value-q.basis) (q.establishedCoveredEarnings.getD (q.value-q.basis)) else 0
 (n,n)
theorem earnings_spent (q : Distribution) (v : Nat × Nat) :
 some (transfer q)=some v ↔ v.1=v.2 ∧ v.1≤q.value-q.basis ∧
   (¬appliesToStock q → v.1=0) ∧
   (appliesToStock q → (q.establishedCoveredEarnings=none→v.1=q.value-q.basis) ∧
      (∀ n∈q.establishedCoveredEarnings,v.1=min n (q.value-q.basis))) := by
 cases v;cases p:appliesToStock q <;>cases k:q.establishedCoveredEarnings <;>simp [transfer,k,p] <;>grind

def standIn (p : Bool × Bool × Bool × Bool) :=
 p.1 && p.2.1 && p.2.2.1 && !p.2.2.2
theorem deemed_foreign (p : Bool × Bool × Bool × Bool) (v : Bool) :
 some (standIn p)=some v ↔ (v=true ↔ p.1 ∧ p.2.1 ∧ p.2.2.1 ∧ ¬p.2.2.2) := by
 cases v <;>simp [standIn,and_assoc]
def limitForRedemption (q : Bool × Nat × Nat) :=
 if q.1 then min q.2.1 q.2.2 else 0
theorem capped_by_dividend (q : Bool × Nat × Nat) (v : Nat) :
 some (limitForRedemption q)=some v ↔
   (¬q.1→v=0) ∧ v≤q.2.2 ∧ v≤q.2.1 ∧ (q.1→v=q.2.2 ∨ v=q.2.1) := by
 simp [limitForRedemption];grind
def noBook : Distribution := ⟨true,true,false,true,false,true,40000,22000,none⟩
end TaxLaw.AssetCharacterLaw
