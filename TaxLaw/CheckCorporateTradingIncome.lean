import TaxLaw.CheckCorporateTradingDates

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open California (Date)
open ConstructionLaw (Item7704 TradeYield Flow qualifiesAs)

namespace Traded

/-- PL 119–21 §70524 starts after 2025. This enumeration uses the
    language of (d)(1)(E) immediately preceding the amendment. -/
def ListedYield (k : TradeYield) :=
  k ∈ [.interest false false,.dividend,.rent856dModified,.realPropertyGain,.industrialCO2,
         .listedResourceOperation true true,.moveOrStoreFuelBCDEAlcoholOrBiodiesel]

theorem older_yields (k : TradeYield) : ConstructionLaw.passiveType .codeAt2025 2025 k ↔ ListedYield k := by
  cases k <;> simp [ConstructionLaw.passiveType,ConstructionLaw.changes,Conform.qualifyingType,ListedYield]

def Qualifies2025 : Item7704 → Prop
  | .produced k | .gainOnCapitalOr1231bInvestment k => ListedYield k
  | .ordinaryCourseRealSale _ | .qualified851b2AOr856c2 => True
  | .eligibleCommodityOrContract b => b = true
  | .other => False

theorem eligible_income_routes (k : Item7704) :
    qualifiesAs .codeAt2025 2025 k ↔ Qualifies2025 k := by
  cases k <;> simp [qualifiesAs,Qualifies2025,older_yields]

structure PassiveIncome where
  completeListOfPrecedingTaxYearsSinceFirstPublicYearOfFirmOrPredecessor :
      List (Date × Conform.QualificationYear)
  receipts : List Flow
  inadvertentFailureDetermined : Bool
  curedWithinReasonableTime : Bool
  agreedToRequiredPaymentsOrAdjustments : Bool
  deriving Repr, ToJson, FromJson

def yearTest (p : PassiveIncome) : Conform.QualificationYear :=
  ⟨ConstructionLaw.ledgerGross p.receipts, ConstructionLaw.ledgerEligible .codeAt2025 2025 p.receipts,
   p.inadvertentFailureDetermined, p.curedWithinReasonableTime, p.agreedToRequiredPaymentsOrAdjustments⟩

def incomeEvidence (p : PassiveIncome) (e : ElectionHistory) (now : Date) :=
  ConstructionLaw.meaningful (yearTest p) &&
  p.completeListOfPrecedingTaxYearsSinceFirstPublicYearOfFirmOrPredecessor.all (fun row =>
    row.1.valid && row.1.stamp < now.stamp &&
    (row.1.stamp ≤ historyFrom e || ConstructionLaw.meaningful row.2))

def passive (p : PassiveIncome) (e : ElectionHistory) :=
  Conform.safeYear (yearTest p) &&
  p.completeListOfPrecedingTaxYearsSinceFirstPublicYearOfFirmOrPredecessor.all (fun row =>
     row.1.stamp ≤ historyFrom e || Conform.safeYear row.2)

def SafeHistory (p : PassiveIncome) (e : ElectionHistory) :=
    ConstructionLaw.Satisfied (yearTest p) ∧
    ∀ r ∈ p.completeListOfPrecedingTaxYearsSinceFirstPublicYearOfFirmOrPredecessor,
      LookBack e r.1 → ConstructionLaw.Satisfied r.2

theorem all_later_years (p : PassiveIncome) (e : ElectionHistory) :
    passive p e ↔ SafeHistory p e := by
  simp [passive, SafeHistory, ←years_of_cohort, ConstructionLaw.ninety_or_cured]
  grind

/-- Count an inventory sale's full gross proceeds. Applicability of
    851(b)(2)(A) or 856(c)(2) is an additional route, counted once. -/
theorem item_totals (p : PassiveIncome) :
    (yearTest p).gross = (p.receipts.map Prod.snd).sum ∧
    (yearTest p).qualifying =
      ((p.receipts.filter (fun a => qualifiesAs .codeAt2025 2025 a.1)).map Prod.snd).sum := by
  simp only [yearTest,ConstructionLaw.ledgerGross,ConstructionLaw.ledgerEligible]
  induction p.receipts with
  | nil => simp
  | cons a xs ih =>
    cases h:qualifiesAs .codeAt2025 2025 a.1 <;>
      simp [h,ConstructionLaw.countEligible,ConstructionLaw.inventory_no_offset,ih]

def incomeExample (n : Nat) : PassiveIncome :=
  ⟨[],[(.ordinaryCourseRealSale 900,900),(.produced (.newRouteOnly .moveOrStoreHydrogen),n)],false,false,false⟩

theorem inventory_cost_and_year_of_change :
    Conform.safeYear (yearTest (incomeExample 100)) ∧
    ¬Conform.safeYear (yearTest (incomeExample 101)) ∧
    (yearTest (incomeExample 100)).gross = 1000 := by decide +kernel

end Traded
end TaxLaw.CheckCorporate
