import TaxLaw.InventoryCare
namespace TaxLaw.Sections
open Lean
open Norms
def museumStop : Norms.Rule :=
  ⟨.unlessTail,"the museum is a nonprofit museum described in subdivision (c) of Section 6366.4, and uses the donated property exclusively for display purposes within a museum",.plain,"A museum",.shallNotLaw,"be a qualifying donee organization under this section"⟩

-- These are independent paths. §6366.4(d) limits purchases to
-- two named institutions. §6403 incorporates subdivision (c).
structure Museum where
  nonprofit : Bool
  significantFreeSpace : Bool
  freeSixHoursInEveryOpenMonth : Bool
  segmentAdmittedFree : Bool
  withinMuseumDisplayOnly : Bool
  deriving Repr,ToJson,FromJson

def openMuseum (q : Museum) := museum6403 q.nonprofit q.significantFreeSpace
     q.freeSixHoursInEveryOpenMonth q.segmentAdmittedFree
def recipient (hereAndPublic : Bool) : Option Museum → Shops.Donate
  | none => ⟨hereAndPublic,false,false,false⟩
  | some q => ⟨hereAndPublic,true,openMuseum q,q.withinMuseumDisplayOnly⟩
theorem qualifying_museum (s : Bool) (q : Museum) :
    let publicDisplay := openMuseum q && q.withinMuseumDisplayOnly
    Quoted.interpret (.directive museumStop) (some true) (conveyed (some publicDisplay) none) =
         yesEntry .deny (!publicDisplay) ∧
    (Shops.eligibleDonee (recipient s (some q)) ↔ s ∧ publicDisplay) ∧
    Shops.eligibleDonee (recipient s none) = s := by
  refine ⟨excepted_effect museumStop .unlessTail _ _ (by check_words) rfl (by decide) rfl rfl rfl,?_⟩
  simp [Shops.eligibleDonee,recipient]

def purchasedExhibit (q : Museum) (namedInstitution regularAndProperOperator
    museumPieceNotOperational sprungInstantTemporaryHousing : Bool) :=
  namedInstitution && regularAndProperOperator && openMuseum q &&
    q.withinMuseumDisplayOnly && (museumPieceNotOperational || sprungInstantTemporaryHousing)
theorem buying_and_receiving (q : Museum) (p r h : Bool) :
    ¬purchasedExhibit q false p r h ∧
    (purchasedExhibit q true true false true ↔ Shops.eligibleDonee (recipient true (some q))) := by
  simp [purchasedExhibit,Shops.eligibleDonee,recipient]
end TaxLaw.Sections
