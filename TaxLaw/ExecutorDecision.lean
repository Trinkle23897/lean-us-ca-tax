import TaxLaw.AlternateValues
import TaxLaw.AssetRules
import TaxLaw.FamilyBasis
import TaxLaw.Transfers
namespace TaxLaw.Norms
open Lean
open Succession
open California (Date)
theorem conditional_procedure :
    Quoted.interpret (.directive executorElection) (some true) (conveyed none none) = .review ∧
    Quoted.interpret (.directive executorElection) (some true) (conveyed none none (some true)) =
        yesEntry .require true := by
  have k : executorElection.valid := by check_words
  constructor
  · simp only [Quoted.interpret,Quoted.Piece.valid,k,Bool.not_true,Bool.false_eq_true,ite_false]
    rfl
  · exact consequence executorElection _ _ _ _ k rfl (by simp) rfl

theorem terminal_date (due submitted : Date) (a b : Valuation) :
    let late := decide ((later due 12).stamp < submitted.stamp)
    Quoted.interpret (.directive outerYear) (some true) (conveyed (some late) none) =
       yesEntry .forbid late ∧
    (late → yes2032 true due (some submitted) a b = false) ∧
    yes2032 true due (some (later due 12)) a b = reducedBoth a b := by
  refine ⟨sufficient_effect outerYear .ifTail _ _ (by check_words) rfl (by decide) rfl rfl rfl,?_⟩
  simp [yes2032];grind

-- After the final effective filing; protective elections,
-- pre-deadline superseding returns and extensions are separate.
def final2032 (effectiveElection : Bool) (choiceOnSubsequentReturn : Bool) :=
  effectiveElection || choiceOnSubsequentReturn
theorem no_later_revocation (y : Bool) : final2032 true y := by rfl

theorem inherits_long (basisUnder1014 withinYear : Bool) :
    Lists.read (.logic .allOf) [12,13]
      (OrdinaryBase.evidenceFor [(12,basisUnder1014),(13,withinYear)]) =
      .resolved (.test (.condition (Assets.holding (.death basisUnder1014 withinYear) == .deemLong))) := by
  evaluate_group
  cases basisUnder1014 <;> cases withinYear <;> rfl

-- One inherited fee-simple interest. The consistent basis
-- ceiling is assumed equal to the final applicable valuation.
def inheritedFee (d : Date) (m next : Nat) (elected : Bool) : Disposition.OnDeath :=
  ⟨.inheritedIncludingEstate,d,true,false,
     if elected then .alternate2032 next else .marketOnDeath,
     0,m,false,0,0,none,true,some (if elected then next else m),none⟩
def outrightLand (d : Date) (m former : Nat) : Realty.Transfer :=
  ⟨d,true,true,true,.none,former,m,none⟩
theorem separate_bases (d : Date) (m former next : Nat) (chosen : Bool) :
    let b := inheritedFee d m next chosen
    Disposition.applies1014 b ∧ Disposition.deathBasis b = (if chosen then next else m) ∧
    (Realty.value (outrightLand d m former) former).transferDateBase = m := by
  cases chosen <;> simp [Disposition.applies1014,Disposition.fromEstate,Disposition.deathBasis,
      Disposition.donorAgain,Disposition.usualValue,Disposition.generalValue,Disposition.cap1014,
      inheritedFee,Realty.value,outrightLand,Realty.presumptive,California.Property.ownershipChange]
end TaxLaw.Norms
