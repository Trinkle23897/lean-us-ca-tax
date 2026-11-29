import TaxLaw.SpecificBases
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (ShareAdjustment DividendFacts)
structure FederalRedemption where
 earliestAnnouncement : California.Date
 noOtherOverride : Bool
 stock : DividendFacts
 deriving Repr,FromJson,ToJson
def afterT8724 (p : FederalRedemption) :=
 p.noOtherOverride && p.earliestAnnouncement.valid && p.earliestAnnouncement.stamp≥19960617 &&
   p.earliestAnnouncement.stamp≤20251231 && (p.stock.redemptionPartialLiquidationOrNonProRata || p.stock.optionsOr304CausedDividend)
def tdStock (d : DividendFacts) :=
 { d with heldFromInceptionNoOutsideEarningsConsistentWithPurpose:=false,qualifying243NoOutsideGroupEarnings:=false }
def tdSale (p : FederalRedemption) :=
 if afterT8724 p then adjustStock false (tdStock p.stock) else none
/-- 26 CFR §1.1059(e)-1 displaces §1059(d)(6) and (e)(2)
    for (e)(1) dividends, including exchanges under §356.
    This does not resolve qualified preferred protection. -/
theorem redemption_precedes_two_exclusions (p : FederalRedemption) (v : ShareAdjustment) :
 tdSale p=some v ↔ afterT8724 p ∧ p.stock.yearOfReceipt=2025 ∧ p.stock.corporateRecipient ∧
 p.stock.grossInclusion≤Disposition.grossDividend false p.stock ∧
 p.stock.allowed243or245or245A≤p.stock.grossInclusion ∧ ¬Disposition.preferredProtection p.stock ∧
 v=newShare false p.stock := by
 by_cases h:afterT8724 p
 case neg=>simp [tdSale,h]
 have k:Disposition.forced (tdStock p.stock) := by simp [afterT8724,tdStock,Disposition.forced] at *;grind
 have a:newShare false (tdStock p.stock)=newShare false p.stock:=rfl
 rw [tdSale,ite_eq_left h,basis_or_gain]
 simp only [Consequence,reliable,Required,a,k]
 simp [h,excepted,tdStock,Disposition.preferredProtection,Disposition.grossDividend,allowedDividend]
 grind
def affiliatedBuyout : FederalRedemption :=
 ⟨⟨2025,8,4⟩,true,
  {(ordinaryFacts excessCash) with
    redemptionPartialLiquidationOrNonProRata:=true,qualifying243NoOutsideGroupEarnings:=true,
    overTwoYearsBeforeEarliestDeclarationAnnouncementOrAgreement:=true,allowed243or245or245A:=100000}⟩
end TaxLaw.ReplacementLaw
