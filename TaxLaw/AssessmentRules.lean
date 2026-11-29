import TaxLaw.AssessmentQuestions
namespace TaxLaw.Assess
open Lean
open ByText (fromRule Deduction pending)
def findRule : Code → Question → Deduction Reply
 | .titleTest,.title x => fromRule .title (titleFor x) (TitleRules x) (filing_by_definition x)
 | .marriedTest,.pair x => fromRule .married (marry x) (MaritalTerms x) (status_by_reference x)
 | .adoptMarried,.pairCA x d =>
    fromRule .married (asAdopted d (marry x)) (fun m => ¬d ∧ MaritalTerms x m) (interpreted_marriage x d)
 | .former,.divorce x => fromRule .useFormer (some (readFormer x)) _ (after_termination x)
 | .adoptHead,.headCA x d => fromRule .head (sameHead x d) (HeadRules x d) (meaning_for_state x d)
 | .adoptWidow,.widow x => fromRule .surviving (sameWidow x) (StateWidow x) (meaning_of_widow x)
 | .registeredPair,.partner x => fromRule .substitution (substitution x) (PartnerRule x) (who_is_substituted x)
 | .usTable,.table x => fromRule .table (some (tableOrder false x)) (TaxTableRule false x) (assigned_row false x)
 | .stateTable,.table x => fromRule .table (some (tableOrder true x)) (TaxTableRule true x) (assigned_row true x)
 | .incomeTax,.rates x => fromRule .rates (rateDecision x) (StateTerms x) (ruling_by_branch x)
 | .healthTax,.surcharge x =>
    fromRule .surcharge (some (Imposition.stateTax x)) (ExtraTax x) (add_after_credits x)
 | .preempts,.levy x => fromRule .prohibited (some (prohibited x)) (LocalBar x) (local_prohibition x)
 | .jointRate,.split x => fromRule .joint (some (jointTaxes x)) (JointTax x) (split_before_rounding x)
 | .claimedIncome,.restored x => fromRule .restoration (restoreOrder false x) (EntitledTo false x)
     (specified_treatment false x)
 | .stateRight,.restored x => fromRule .restoration (restoreOrder true x) (EntitledTo true x)
     (specified_treatment true x)
 | .place,.leg x => fromRule .resident (localStatus x) (fun r => legDates x ∧ ResidentResult x r)
     (branches_of_residence x)
 | .notResident,.nonresidency x => fromRule .nonresident (notHere x) (Nonresident x) (by_complement x)
 | .mixedYear,.yearHere x => fromRule .partYear (partYear x) (ChangesStatus x) (two_portions x)
 | .presumption,.presume x => fromRule .presumption (some (evidenceOrder x)) (EvidenceRule x)
     (which_presumption x)
 | _,_ => pending
def library : ByText.Group Code Question Reply := ⟨Code.words,findRule⟩
abbrev Given := ByText.Input Code Question
abbrev program := library.program
abbrev Enrolled := library.Entry
abbrev Disposition := SourceReading.Decision Reply
abbrev consequence := library.apply
theorem on_text {p : Paragraphs.Page} (c : Enrolled p) (g : Option Bool) (q : Question) (v : Reply) :
    consequence ⟨c.rule,g,q⟩ = .effect v ↔
      g = some true ∧ p.body.map Prod.snd = c.rule.words ∧ (findRule c.rule q).permits v :=
  ByText.full_reading library c g q v
end TaxLaw.Assess
