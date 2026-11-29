import TaxLaw.GroupValuation
namespace TaxLaw.Norms
open Lean
open Assets
theorem earliest_interest (x : Pass) (k : x.entity ≠ .other) :
    Lists.read (.logic .allOf) [100,101] (OrdinaryBase.evidenceFor
      [(100,x.qsbsSaleWithHoldingAsIndividual),(101,x.heldContinuouslyFromAcquisition)]) =
        .resolved (.test (.condition (passthrough x).isSome)) ∧
    (∀ gain b, passthrough x = some (gain,b) →
        gain ≤ x.asIfOriginalInterest ∧ b = x.proportionateBasis) := by
  constructor
  · evaluate_group
    simp [passthrough,k];grind
  · intro g b h; exact (early_share x g b h).2

def continuingGift (gift death qualifyingDistribution : Bool) :=
  if gift || death || qualifyingDistribution then Continuity.sameMannerAndContinuousPeriod else .noSpecialTreatment
theorem still_continuous (g d p : Bool) :
    Lists.read (.logic .anyOf) [113,114,115] (OrdinaryBase.evidenceFor [(113,g),(114,d),(115,p)]) =
      .resolved (.test (.condition (continuingGift g d p == .sameMannerAndContinuousPeriod))) ∧
    businessStock (.transferred (g || d) p) = .preserve (continuingGift g d p) := by
  refine ⟨?_,rfl⟩
  evaluate_group
  cases g <;> cases d <;> cases p <;> rfl

theorem same_issuer_conversion (sole : Bool) :
    businessStock (.conversion sole) = .preserve .sameStockPeriod ↔ sole := by
  cases sole <;> simp [businessStock]

-- Assuming the new stock would not otherwise qualify. A pre-existing
-- limitation survives even if a later acquiring issuer qualifies.
theorem acquiring_issuer (x : Reorganization) (was : x.priorQSBS)
    (event : x.stockExchange368 || (x.stockExchange351 && x.controlsImmediately368c)) :
    Quoted.interpret (.directive transferCeiling) (some true) (conveyed (some x.issuerQualifiedThen) none) =
       yesEntry .deny x.issuerQualifiedThen ∧
    (preserve x = .oldDate none ↔ x.previousFirstTransferCap.isNone ∧ x.issuerQualifiedThen) := by
  refine ⟨sufficient_effect transferCeiling .ifTail _ _ (by check_words) rfl (by decide) rfl rfl rfl,?_⟩
  simp only [preserve,was,event,Bool.true_and,ite_true]
  cases x.previousFirstTransferCap <;> cases x.issuerQualifiedThen <;> simp

def shortTest (shortSale fixedPut regulatedReducedRisk : Bool) :=
  shortSale || fixedPut || regulatedReducedRisk
theorem risk_positions (s p r : Bool) :
    Lists.read (.logic .anyOf) [130,131,132] (OrdinaryBase.evidenceFor [(130,s),(131,p),(132,r)]) =
       .resolved (.test (.condition (shortTest s p r))) := by
  evaluate_group; simp [shortTest,Bool.or_assoc]
theorem short_in_family (own other : Bool) (first start : Nat) :
    Quoted.interpret (.directive relatedOwner) (some true) (conveyed (some true) none) =
       yesEntry .affirm true ∧
    (hedge (own || other) first start false = none ↔ own ∨ other) := by
  refine ⟨sufficient_effect relatedOwner .purposes _ _ (by check_words) rfl (by decide) rfl rfl rfl,?_⟩
  cases own <;> cases other <;> simp [hedge]

-- These two conditions lift this particular bar. Qualification
-- still requires every independent issue and active-business test.
theorem hedge_election (first start : Nat) (elect : Bool) :
    Lists.read (.logic .allOf) [127,128] (OrdinaryBase.evidenceFor
       [(127,QSBS.tier first start != .unavailable),(128,elect)]) =
       .resolved (.test (.condition (hedge true first start elect == some true))) ∧
    (hedge true first start elect = some true ↔ QSBS.tier first start ≠ .unavailable ∧ elect) := by
  constructor
  · evaluate_group
    unfold hedge
    cases QSBS.tier first start <;> cases elect <;> rfl
  · simp [hedge]

theorem secretary_regulations :
    Quoted.interpret (.directive stockGuidance) (some true) (conveyed none none) = yesEntry .require true ∧
    businessStock .regulations = .consult1244d2AndAntiAvoidanceRegulations :=
  ⟨legal_finding stockGuidance (by check_words) rfl rfl _ rfl,rfl⟩
end TaxLaw.Norms
