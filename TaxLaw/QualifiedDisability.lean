import TaxLaw.SavingsAuthority
namespace TaxLaw.ExclusionLaw
open Lean
-- §529A(e)(3), (5), (6). The statute's examples are
-- inclusive. Other expenses need an independent regulatory basis.
structure DisabilityCost where
  forEligibleOwnerOfQualifiedProgram : Bool
  relatedToBlindnessOrDisability : Bool
  listedOrAllowedUnderRegulations : Bool
  amount : Nat
  deriving Repr,ToJson,FromJson
def qualifiesExpense (x : DisabilityCost) :=
 if x.forEligibleOwnerOfQualifiedProgram && x.relatedToBlindnessOrDisability &&
    x.listedOrAllowedUnderRegulations then x.amount else 0
theorem if_for_owner (x : DisabilityCost) (v : Nat) :
 some (qualifiesExpense x)=some v ↔
 if x.relatedToBlindnessOrDisability ∧ x.listedOrAllowedUnderRegulations ∧
   x.forEligibleOwnerOfQualifiedProgram then v=x.amount else v=0 := by
 simp [qualifiesExpense];grind

def olderEligibility (x : Disability) := if x.year=2025 then eligibility false x else none
theorem short_window (x : Disability) (v : Bool × Bool) :
 olderEligibility x=some v ↔ x.year=2025 ∧ v.2=false ∧
   (v.1=true ↔ x.onsetAge<26 ∧ (x.entitledSSAIIorXVIForImpairment ∨ provesDisability x)) := by
 simp [olderEligibility,criteria_only,←onset_first,eligiblePerson,Savings.onset];grind

-- Annual 1099-QA excluding returns of excess and State claims.
-- .death is a payment to beneficiary or estate on/after death.
def disabledDraw (ca : Bool) (x : Savings.ABLE) :=
 if Savings.admissible x then some (Savings.disability ca x) else none
theorem proportional_reading (ca : Bool) (x : Savings.ABLE) (v : Savings.Charge) :
 disabledDraw ca x=some v ↔ Savings.admissible x ∧
 BasisAndIncome ca x.annual x.qualifiedDisabilityExpenses v := by
 by_cases a : Savings.admissible x=true
 · have t : x.annual.earnings≤x.annual.total := by simp [Savings.admissible,Savings.factsOk] at a; grind
   simp [disabledDraw,Savings.disability,a,distribution_parts _ _ _ t]
 · simp [disabledDraw,a]

-- Excess contribution and all allocable earnings actually
-- returned. Loss-adjusted principal and late corrections require
-- separate treatment, as does any §4973 excise.
structure CureABLE where
 forYear : Nat
 excessPrincipal : Nat
 netGainAttributable : Nat
 timelyReceivedIncludingExtensions : Bool
 receivedIncludingEarnings : Nat
 deriving Repr,ToJson,FromJson
def timelyRemoved (x : CureABLE) : Option (Nat × Nat × Nat) :=
 if x.timelyReceivedIncludingExtensions && x.excessPrincipal>0 &&
   x.receivedIncludingEarnings==x.excessPrincipal+x.netGainAttributable then some (x.forYear,x.netGainAttributable,0)
 else none
theorem income_when_contributed (x : CureABLE) (v : Nat × Nat × Nat) :
 timelyRemoved x=some v ↔ x.timelyReceivedIncludingExtensions ∧ x.excessPrincipal≠0 ∧
  v.1=x.forYear ∧ v.2.1+x.excessPrincipal=x.receivedIncludingEarnings ∧ v.2.1=x.netGainAttributable ∧
  v.2.2=0 := by rcases v with ⟨y,e,t⟩;simp [timelyRemoved];grind
def remainingExpense (death : Bool) : Savings.ABLE :=
 ⟨true,25,2025,true,4000,⟨⟨2025,5,30⟩,5000,2000,if death then .death else .none,0,0⟩⟩
end TaxLaw.ExclusionLaw
