import TaxLaw.ExercisedChoice
import TaxLaw.RelatedBuybacks
namespace TaxLaw.Sections
open Lean
open Payout
def deemedRepurchase : Norms.Rule :=
  ⟨.ifLead,"any transaction is treated under section 304(a) as a distribution in redemption of the stock of any corporation, for purposes of subparagraphs (A) and (B)",.plain,"such corporation",.shallLaw,"be treated as purchasing an amount of its stock equal to the amount treated as such a distribution under section 304(a)"⟩

inductive Whose where
  | issuer | acquirer
  deriving Repr,DecidableEq,ToJson,FromJson
structure Chain where
  issuedControlsBuyer : DRD.Stake
  sellersInIssuer : DRD.Stake
  sellersInBuyer : DRD.Stake
  paidPropertyForStockFromShareholder : Bool
  deriving Repr,ToJson,FromJson

-- Control includes applicable attribution under §318
-- as modified by §304(c), including stock received.
def common (x : Chain) := control304 x.sellersInIssuer && control304 x.sellersInBuyer
def ordinaryPurchase (x : Chain) := common x && x.paidPropertyForStockFromShareholder
def bySubsidiary (x : Chain) := x.paidPropertyForStockFromShareholder && control304 x.issuedControlsBuyer
def whoRedeems (x : Chain) :=
  if bySubsidiary x then some Whose.issuer
  else if ordinaryPurchase x then some Whose.acquirer else none
theorem buyer_else_issuer (x : Chain) :
    Lists.read (.logic .allOf) [1,2]
      (OrdinaryBase.evidenceFor [(1,common x),(2,x.paidPropertyForStockFromShareholder)]) =
        .resolved (.test (.condition (ordinaryPurchase x))) ∧
    Lists.read (.logic .allOf) [5,6]
      (OrdinaryBase.evidenceFor [(5,x.paidPropertyForStockFromShareholder),(6,control304 x.issuedControlsBuyer)]) =
        .resolved (.test (.condition (bySubsidiary x))) ∧
    (whoRedeems x = some .issuer ↔ bySubsidiary x) ∧
    (whoRedeems x = some .acquirer ↔ ordinaryPurchase x ∧ !bySubsidiary x) := by
  refine ⟨?_,?_,?_⟩
  · evaluate_group; rfl
  · evaluate_group; rfl
  · unfold whoRedeems;grind

def counterparty (x : RelatedSale) :=
  Chain.mk x.issuerControlsAcquirer x.sellersControlIssuer x.sellersControlAcquirer true
def owner304 : RelatedResult → Option Whose
  | .independent => none
  | .exchange issuer | .distribution issuer .. => some (if issuer then .issuer else .acquirer)

theorem both_classifications (ca : Bool) (x : RelatedSale) :
    owner304 (related ca x) = whoRedeems (counterparty x) := by
  simp only [whoRedeems,bySubsidiary,ordinaryPurchase,common,counterparty,related]
  grind [owner304]

theorem control_at_half :
    control304 ⟨5000,0⟩ = true ∧ control304 ⟨0,5000⟩ = true ∧
    Assets.control 500000 500000 = false := by decide +kernel

-- Attribution from holders into the corporation under §318(a)(3)(C)
-- below 50% is proportionate for the common-control test only.
theorem modifications318 (u v : Nat) (_valid : 0 < u ∧ u ≤ v) :
    (companyLink false true u v =
      if v > 20*u then (0,1) else if v > 2*u then (u,v) else (1,1)) ∧
    companyLink true true u v = (1,1) ∧ companyLink true false u v = (u,v) := by
  simp [companyLink]
end TaxLaw.Sections
