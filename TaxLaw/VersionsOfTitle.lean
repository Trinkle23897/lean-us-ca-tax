import TaxLaw.RealtyAccrual
namespace TaxLaw.RealLaw
open Lean
def eventUnder (prior : Bool) (t : Realty.Transfer) :=
  if prior then earlierFamilies t else familyEvent t
theorem confirm_transfer (prior : Bool) (t : Realty.Transfer) (v : AtEvent) :
   eventUnder prior t = some v ↔
   let c := if prior then noExtraWindow t else t
   t.date.valid2025 ∧ filed c ∧ v = result19 c := by
  cases prior
  · exact claim_and_valuation _ _
  · exact ordinary_window _ _
-- RTC §18031. Use only for a confirmed conforming basis in this
-- transaction. The two methods and their contingencies match §1014
-- and §1015 individually. No conclusion about unverified adoptions.
def basisForState (p : Wealth.Parcel) := basisOf (deathForm p) p
theorem chapter_o (p : Wealth.Parcel) (v : Wealth.Basis) :
    basisForState p = some v ↔ p.title.date.valid2025 ∧ details p ∧ proper p v := by
  simp [basisForState,two_methods]
end TaxLaw.RealLaw
