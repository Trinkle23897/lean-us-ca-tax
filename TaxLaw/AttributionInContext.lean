import TaxLaw.LossOwnersAndCredits
namespace TaxLaw.BarrierLaw
open Lean
-- The cross-references in §318(b) have their own purposes and
-- modifications. They do not imply that 318(a) is unmodified
-- or that the §318(b) list is the sole source of express uses.
inductive Scope318
 | redemption302 | related304 | disposition306b1A | purchase338h3
 | limits382l3 | realty856d | controlled958b | information6038e2
 | otherExpress | noApplication
 deriving Repr,DecidableEq,ToJson,FromJson
structure OwnStock where
 reference : Scope318
 expresslyMadeApplicableAndChangesSettled : Bool
 sCorporation : Bool
 decidingOwnershipOfOwnStock : Bool
 bothOptionAndFamily : Bool
 deriving Repr,FromJson,ToJson
def alternateRoutes (x : OwnStock) :=
 if x.expresslyMadeApplicableAndChangesSettled && x.reference != .noApplication then
   some (x.reference != .otherExpress, x.sCorporation && !x.decidingOwnershipOfOwnStock, x.bothOptionAndFamily)
 else none
def ExpressUses := [Scope318.redemption302,.related304,.disposition306b1A,.purchase338h3,
  .limits382l3,.realty856d,.controlled958b,.information6038e2]
theorem s_substitution (x : OwnStock) (v : Bool × Bool × Bool) :
 alternateRoutes x=some v ↔ x.expresslyMadeApplicableAndChangesSettled ∧
  (x.reference∈ExpressUses ∨ x.reference=.otherExpress) ∧
  (v.1=true ↔ x.reference∈ExpressUses) ∧
  (v.2.1=true ↔ x.sCorporation ∧ ¬x.decidingOwnershipOfOwnStock) ∧
  v.2.2=x.bothOptionAndFamily :=by
 have f:(x.reference∈ExpressUses ↔ x.reference≠.otherExpress ∧ x.reference≠.noApplication):=by
  cases x.reference <;>decide
 rcases v with ⟨a,b,c⟩
 simp [alternateRoutes,f];grind

end TaxLaw.BarrierLaw
