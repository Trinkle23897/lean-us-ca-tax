import TaxLaw.SingleArticleOutcomes

namespace TaxLaw.SectionDecisionsLaw
open Lean

/-! Integer values retain the units in the referenced model. An error
    explaining missing facts is carried through as an error. -/

deriving instance DecidableEq, ToJson for Except
set_option linter.checkUnivs false in
deriving instance ToJson, FromJson for Sum

instance {n : Nat} : ToJson (Fin n) := ⟨fun x => toJson x.val⟩
instance {n : Nat} : FromJson (Fin n) where
  fromJson? j := do
    let i ← j.getNat?
    if h : i < n then return ⟨i,h⟩ else throw s!"Expected a number below {n}"

end TaxLaw.SectionDecisionsLaw
