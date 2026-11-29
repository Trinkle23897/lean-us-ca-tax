import TaxLaw.AwardsReturn
namespace TaxLaw.OrdinaryBase
open Lean
open Definitions Lists
def excluded67 (year : Nat) : Category → Nat
  | .interest163 => 2
  | .taxes164 => 3
  | .casualtyTheftOrGaming165 => 4
  | .charity170or642c => 5
  | .medical213 => 6
  | .impairment190b3necessaryAtWork162 => 7
  | .estate691c => 8
  | .personalAssetShortSale => 9
  | .claim1341 => 10
  | .annuity72b3 => 11
  | .bond171 => 12
  | .cooperative216 => 13
  | .educator => if year > 2025 then 14 else 0
  | .other | .caClaim17049 | .caUtility17208 => 0

def categories67 := codes 2 13
-- The 13th entry in the CURRENT statute is delayed by the effective
-- date in Public Law 119-21. It does not affect 2025 returns.
theorem excepted_item (k : Category) (n year : Nat) :
    Lists.read (.logic .excludeAny) categories67
      (matchedFacts categories67 (· == excluded67 year k)) =
      if miscellaneous false year k n then .review else .resolved (.test .excluded) := by
  rw [all_tests _ _ _ (by decide)]
  cases k <;> simp only [miscellaneous,excluded67]
  all_goals try decide +kernel
  all_goals by_cases step : year > 2025 <;>
    simp [step,show (year ≤ 2025) ↔ ¬year>2025 by omega] <;> decide +kernel

def workInjuryExpense (handicapped190b3 connectedWorkplace essentialForWork sec162 : Bool) :=
  if handicapped190b3 && connectedWorkplace && essentialForWork && sec162 then
    Category.impairment190b3necessaryAtWork162 else .other
theorem impairment_exception (x y z w : Bool) (n : Nat) :
    miscellaneous false 2025 (workInjuryExpense x y z w) n = false ↔ x ∧ y ∧ z ∧ w := by
  unfold workInjuryExpense; grind [miscellaneous]

def memberMinimum (lossFromNetRedemptions : Bool) (regulated : Option Nat) :=
  if lossFromNetRedemptions then regulated else none
def testsRIC (q : Entity) (issued traded : Bool) :=
  evidenceFor [(19,issued),(20,traded),(21,q.minimumHoldersThroughoutYear ≥
    min 500 (q.netRedemptionAndRegulatedLowerRequirement.getD 500))]
theorem investment_bypass (p : Entity) (offered traded : Bool) (ric : p.regulatedInvestmentCompany)
    (agrees : p.continuousPublicOfferingOrRegularEstablishedMarketTrades = (offered || traded))
    (noneOther : !p.cooperativeOrREIT ∧ !p.estateOrTrust) :
    Lists.read (.logic .anyOf) [19,20,21] (testsRIC p offered traded) =
      .resolved (.test (.condition (!antiBypass p))) := by
  unfold testsRIC
  evaluate_group
  simp [antiBypass,ric,agrees]; grind
theorem fiduciary_exception (q : Entity) (a : Int) (other trustOnly allowances : Nat) :
    (q.cooperativeOrREIT ∨ q.estateOrTrust ∧ !q.regulationsCoverFiduciary → !antiBypass q) ∧
    memberMinimum false (some other) = none ∧
    miscLimit false (.estateOrTrust a trustOnly allowances) =
      .agiWithRequiredSubchapterJAdjustments (a-trustOnly-allowances) := by
  refine ⟨?_,rfl,rfl⟩
  simp [antiBypass]; grind
end TaxLaw.OrdinaryBase
