import TaxLaw.BillForWages
namespace TaxLaw.Sections
open Lean
open Norms Payout
def exchangePriority : Norms.Rule :=
  ⟨.exceptLead,"as otherwise provided in this paragraph",.plain,"subsection (a) (and not section 351 and not so much of sections 357 and 358 as relates to section 351)",.shallLaw,"apply to any property received in a distribution described in subsection (a)"⟩
def corporateConstructive : Norms.Rule :=
  ⟨.plain,"",.plain,"Section 318(a) (relating to constructive ownership of stock)",.shallLaw,"apply for purposes of determining control under this section"⟩
def stockForStock : Norms.Rule :=
  ⟨.whereLead,"1 or more persons in control of the issuing corporation transfer stock of such corporation in exchange for stock of the acquiring corporation",.plain,"the stock of the acquiring corporation received",.shallLaw,"be taken into account in determining whether such person or persons are in control of the acquiring corporation"⟩
def foreignRegulations : Norms.Rule :=
  ⟨.inCase,"any acquisition to which subsection (a) applies in which the acquiring corporation or the issuing corporation is a foreign corporation",.plain,"the Secretary",.shall,"prescribe such regulations as are appropriate in order to eliminate a multiple inclusion of any item in income by reason of this subpart and to provide appropriate basis adjustments (including modifications to the application of sections 959 and 961)"⟩

-- Regulatory duties under §304(b)(4)–(6). Which adjustments
-- eliminate double inclusion and their amounts depend on regulations.
def steps351 (x : Chain) (distribution301 : Bool) :=
  whoRedeems x == some .acquirer && distribution301
def groupChanges (applies transferBetweenMembers neededForPurpose intraStock : Bool) :=
  let duty := applies && transferBetweenMembers && neededForPurpose
  (duty && intraStock,duty)
theorem corporate_adjustments (x : Chain) (general issuerForeign buyerForeign distribution301 : Bool)
    (member intra needed : Bool) :
    let applies := (whoRedeems x).isSome
    let foreign := applies && (issuerForeign || buyerForeign)
    Quoted.interpret (.directive exchangePriority) (some true) (conveyed (some (!general)) none) =
      yesEntry .affirm general ∧
    Quoted.interpret (.directive foreignRegulations) (some true) (conveyed (some foreign) none) =
      yesEntry .require foreign ∧
    (steps351 x distribution301 ↔ ordinaryPurchase x ∧ ¬bySubsidiary x ∧ distribution301) ∧
    ((groupChanges applies member needed intra).1 ↔
        (groupChanges applies member needed intra).2 ∧ intra) := by
  refine ⟨?_,sufficient_effect foreignRegulations .inCase _ _ (by check_words) rfl (by decide) rfl rfl rfl,?_⟩
  · simpa using excepted_effect exchangePriority .exceptLead (!general) .affirm
       (by check_words) rfl (by decide) rfl rfl rfl
  · simp [steps351,whoRedeems,groupChanges]; grind

-- Each link is independently measured on vote OR value; percentages
-- of two controlling links are not multiplied. Slices of direct and
-- attributed ownership must be de-duplicated, with one common denominator.
def chainControl (stakes : List DRD.Stake) := !stakes.isEmpty && stakes.all control304
def addShares (afterExcludingNew attributedReceived : DRD.Stake) : DRD.Stake :=
  {voteBP := afterExcludingNew.voteBP + attributedReceived.voteBP,
   valueBP := afterExcludingNew.valueBP + attributedReceived.valueBP}
def countEach (issuer : DRD.Stake) (personsTransferring : Nat) (buyerAfter : DRD.Stake) :=
  personsTransferring ≥ 2 && control304 issuer && control304 buyerAfter
theorem constructive_control (s b n : DRD.Stake) (exchange : Bool) (p : Nat) (others : List DRD.Stake) :
    Quoted.interpret (.directive corporateConstructive) (some true) (conveyed none none) =
       yesEntry .affirm true ∧
    Quoted.interpret (.directive stockForStock) (some true) (conveyed (some (control304 s && exchange)) none) =
       yesEntry .affirm (control304 s && exchange) ∧
    (countEach s p (addShares b n) ↔ 2 ≤ p ∧ control304 s ∧
      (5000 ≤ b.voteBP+n.voteBP ∨ 5000 ≤ b.valueBP+n.valueBP)) ∧
    (chainControl (s::others) ↔ control304 s ∧ ∀ k ∈ others, control304 k) := by
  refine ⟨legal_finding corporateConstructive (by check_words) rfl rfl _ rfl,
    sufficient_effect stockForStock .whereLead _ _ (by check_words) rfl (by decide) rfl rfl rfl,?_⟩
  simp [countEach,addShares,chainControl,control304,and_assoc]
end TaxLaw.Sections
