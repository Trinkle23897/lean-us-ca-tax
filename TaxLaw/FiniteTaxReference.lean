import TaxLaw.MarketEntries

namespace TaxLaw.BusinessCreditsLaw
open Lean
scoped instance {n : Nat} : ToJson (Fin n) where
  toJson x := toJson x.val
scoped instance {n : Nat} : FromJson (Fin n) where
  fromJson? j := do
    let i ← j.getNat?
    if h : i < n then return ⟨i,h⟩ else throw "Reference index out of range."

end TaxLaw.BusinessCreditsLaw
