import TaxLaw.CollectionOfRollDifferences
import TaxLaw.SharesOfAddedLevy

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SupplementCollectionAndShareQuery where
  | tax75z51 (x : California.Date × Bool × Nat)
  | tax75z52 (x : SupplementalCollection)
  | tax75z54 (x : Supp.Lien × Bool)
  | tax75z55 (x : RealEstateLaw.SmallBill)
  | tax75z60 (x : Supp.Administrative)
  | tax75z65 (x : FirstCountyGrant)
  | tax75z70 (x : RollDistribution)
  deriving Repr, FromJson, ToJson

def managingSupplementTaxesPlan : SupplementCollectionAndShareQuery → Plan Effect
  | .tax75z51 x => ⟨"75.51",supplementalBillContent x⟩
  | .tax75z52 x => ⟨"75.52",billDelinquency x⟩
  | .tax75z54 x => ⟨"75.54",beforeBillLien x⟩
  | .tax75z55 x => ⟨"75.55",inexpensiveSupplement x⟩
  | .tax75z60 x => ⟨"75.60",reserveAdministration x⟩
  | .tax75z65 x => ⟨"75.65",firstCountyClaims x⟩
  | .tax75z70 x => ⟨"75.70",supplementalDistributions x⟩

abbrev managingSupplementTaxesRule := readPlan managingSupplementTaxesPlan
theorem managingSupplementTaxes_cases (k : String) (q : SupplementCollectionAndShareQuery) (v : Judgments Effect) :
    resolve (managingSupplementTaxesRule k) q = some v ↔ permits (managingSupplementTaxesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
