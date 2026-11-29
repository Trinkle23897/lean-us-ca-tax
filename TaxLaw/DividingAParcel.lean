import TaxLaw.FiveEarlierLosses
import TaxLaw.SubdividedLots
namespace TaxLaw.AssetCharacterLaw
open Lean
open Markets (Tract RealEstate)
inductive Improver where
  | onSale | taxpayer | family267 | controlledFirm | shareholderOfS
  | partnerOfFirm | lessee (receivedAsIncome : Bool) | government (additionToBasis : Bool) | other
  deriving Repr,ToJson,FromJson
def ownerImproved : Improver → Bool
 | .other => false
 | .lessee b | .government b => b
 | _ => true

/-- US already specifies C corps and S-corp improvements.
    RTC 24990.4 writes those two conditions into corporate law from 1997. -/
def improve (ca : Bool) (q : Nat × Bool × List Improver) :=
 if ca && q.1<1997 then none else some (!q.2.1,q.2.2.any ownerImproved)
theorem attributed_work (ca : Bool) (q : Nat × Bool × List Improver) (v : Bool × Bool) :
 improve ca q=some v ↔ (ca→q.1≥1997) ∧ (v.1=true ↔ ¬q.2.1) ∧
   (v.2=true ↔ ∃ c∈q.2.2, ownerImproved c) := by
 rcases v with ⟨x,y⟩
 simp [improve];grind

/-- All current lots separately qualify. The result only identifies
    the part treated as dealer gain. It does not infer basis character
    under independent sections. Amounts are twentieths of a dollar. -/
def sixthYear (p : Tract) :=
 if Markets.safeHarbor p then
   let f:=Markets.sixth p
   some (f,p.lotsThisYear.map (fun x=>if f then Markets.ordinaryTwentieths x else 0))
 else none
theorem all_this_year (q : Tract) (v : Bool × List Nat) :
 sixthYear q=some v ↔ ¬q.cCorporation ∧ ¬q.otherPropertyHeldForCustomersThisYear ∧
  ¬q.anyPiecePreviouslyDealerOutsideException ∧ (∀ l∈q.lotsThisYear,Markets.lotOK l) ∧
  (v.1=true ↔ q.lotsThisYear.length ≥ 6 ∨
      (¬q.completedFiveYearGapBeforeFirstSale ∧ q.salesBeforeThisYear+q.lotsThisYear.length≥6)) ∧
  v.2=q.lotsThisYear.map (fun x=>if v.1 then
      min (20*(Markets.profit x).toNat) (x.price-20*x.sellingExpenses) else 0) := by
 rcases v with ⟨b,l⟩
 have w: Markets.sixth q=true ↔ q.lotsThisYear.length ≥ 6 ∨
      (¬q.completedFiveYearGapBeforeFirstSale ∧ q.salesBeforeThisYear+q.lotsThisYear.length≥6) := by
    cases m:q.completedFiveYearGapBeforeFirstSale <;>simp [Markets.sixth,m];omega
 rw [←w]
 simp only [sixthYear,Markets.ordinaryTwentieths]
 cases a:Markets.sixth q <;>cases b <;> simp [Markets.safeHarbor] <;>grind

def linkedLand (q : Bool × Bool × Bool) :=
 q.1 || q.2.1 || q.2.2
theorem one_tract (q : Bool × Bool × Bool) (v : Bool) :
 some (linkedLand q)=some v ↔ (v=true ↔ q.1 ∨ q.2.1 ∨ q.2.2) := by
 cases v <;>simp [linkedLand,or_assoc,and_assoc]
def parcels (n : Nat) := (Markets.tractExample n 300 true).sales
end TaxLaw.AssetCharacterLaw
