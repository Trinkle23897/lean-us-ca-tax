import TaxLaw.SeparateMortgagePool
import TaxLaw.LongTermCare
namespace TaxLaw.DefinitionLaw
open Lean
/-- The cited NAIC models are the January 1993 versions including
    implementing provisions, as determined by the Secretary.
    §4980C(f) substitutes more stringent state compliance separately
    for each analogous item, including those under §7702B(g). -/
inductive Standard where
 | regulation7AAndAct6B | regulation7B | regulation7C | regulation7D | regulation7E
 | lapse8 | disclosures9ExceptF | underwriting10 | minimum11
 | inflation12SignatureMayBeOnEitherForm | certificates23 | act6C | act6D
 | replacement13 | reporting14AndAnnualAdjustedDenialsByClass
 | filing20 | marketing21ExceptC1C6NoMaterialMisrepresentationNoRequiredInquiry
 | suitable22 | outline24 | guide25
 | act6FIncludingDenialsAndRefundWithin30 | act6G | act6H | act6I | act6J | act7
 | discloseIntentInPolicyAndOutline | offerNonforfeiture | timelyDelivery | denialResponse
 deriving Repr,DecidableEq,ToJson,FromJson
def basicRegulations : List Standard :=
 [.regulation7AAndAct6B,.regulation7B,.regulation7C,.regulation7D,.regulation7E,
  .lapse8,.disclosures9ExceptF,.underwriting10,.minimum11,.inflation12SignatureMayBeOnEitherForm,
  .certificates23,.act6C,.act6D,.discloseIntentInPolicyAndOutline]
def offeringRules : List Standard :=
 [.replacement13,.reporting14AndAnnualAdjustedDenialsByClass,.filing20,
  .marketing21ExceptC1C6NoMaterialMisrepresentationNoRequiredInquiry,.suitable22,.outline24,.guide25,
  .act6FIncludingDenialsAndRefundWithin30,.act6G,.act6H,.act6I,.act6J,.act7,.discloseIntentInPolicyAndOutline]

inductive OptionOffered where
 | reducedPaidUp | extendedTerm | shorterPeriod | approvedSimilar | noneSuitable
 deriving Repr,DecidableEq,ToJson,FromJson
structure TermsOfDefault where
  offeredToHolderIncludingGroup : Bool
  captionedAndEffectiveOnAnyPremiumDefault : Bool
  onlyNecessaryChangesForClaimsPersistencyAndInterestAtApprovedSameFormRates : Bool
  permittedBenefit : OptionOffered
  deriving Repr,ToJson,FromJson
def approvedTerms (t : TermsOfDefault) :=
 t.offeredToHolderIncludingGroup && t.captionedAndEffectiveOnAnyPremiumDefault &&
 t.onlyNecessaryChangesForClaimsPersistencyAndInterestAtApprovedSameFormRates && t.permittedBenefit != .noneSuitable
structure Compliance where
 federal1993ModelsAndImplementingProvisionsMet : List Standard
 stricterAnalogousStateRulesMet : List Standard
 levelPremium : Bool
 defaultOption : Option TermsOfDefault
 disclosedInBoth : Bool
 deriving Repr,ToJson,FromJson
def fulfills (p : Compliance) (k : Standard) :=
  p.stricterAnalogousStateRulesMet.contains k ||
   (if k==.discloseIntentInPolicyAndOutline then p.disclosedInBoth
    else if k==.offerNonforfeiture then p.defaultOption.any approvedTerms
    else p.federal1993ModelsAndImplementingProvisionsMet.contains k)
def Meets (p : Compliance) (k : Standard) :=
 k ∈ p.stricterAnalogousStateRulesMet ∨
 (if k=.discloseIntentInPolicyAndOutline then p.disclosedInBoth = true
  else if k=.offerNonforfeiture then ∃ f, p.defaultOption=some f ∧ approvedTerms f
  else k∈p.federal1993ModelsAndImplementingProvisionsMet)
theorem alternative_for_each (p : Compliance) (k : Standard) :
    fulfills p k=true ↔ Meets p k := by
 unfold fulfills Meets
 cases p.defaultOption <;> simp <;>grind

def protectedPerson (p : Compliance) :=
 basicRegulations.all (fulfills p) && (!p.levelPremium || fulfills p .offerNonforfeiture)
theorem offers_and_terms (p : Compliance) (v : Bool) :
 some (protectedPerson p)=some v ↔ (v=true ↔
    (∀ k∈basicRegulations, Meets p k) ∧ (p.levelPremium → Meets p .offerNonforfeiture)) := by
 rw [Option.some.injEq,Bool.eq_iff_iff,iff_comm]
 simp only [protectedPerson,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,alternative_for_each]
 grind
def protectedEx : Compliance :=
 ⟨basicRegulations++offeringRules,[],true,some ⟨true,true,true,.reducedPaidUp⟩,true⟩
end TaxLaw.DefinitionLaw
