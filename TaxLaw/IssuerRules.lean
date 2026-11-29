import TaxLaw.IssuerQuestions
namespace TaxLaw.EnterpriseLaw
open Lean
open ByText (fromRule Deduction pending)
def findRule : Code → Question → Deduction Reply
 | .federal,.regular x => fromRule .regular (some (Imposition.corporate x)) _ (liability_per_corporation x)
 | .otherUS,.whereElse x => fromRule .whereElse (some (directs x)) _ (consult_other_part x)
 | .blended,.federalChange x => fromRule .federalChange (usSplit x) _ (references_and_rate x)
 | .yearMix,.stateChange x => fromRule .stateChange (stateSplit x) _ (two_calendar_years x)
 | .insurer,.departments x => fromRule .departments (some (sumInstead x)) _ (split_departments x)
 | .foreign,.eci x => fromRule .eci (section882 x) _ (return_of_foreign_firm x)
 | .grouped,.membership x => fromRule .membership (joinInstead x) _ (all_must_consent x)
 | .regulations,.regulation x => fromRule .regulation (some (prescribe x)) _ (consolidated_power x)
 | .referrals,.consultation x => fromRule .consultation (some (related x)) _ (other_group_rules x)
 | .allowance,.allocations x => fromRule .allocations (shared x) _ (one_allowance x)
 | .connections,.nexus x => fromRule .nexus (business x) _ (economic_contact x)
 | .connections,.reindex x => fromRule .reindex (some (revise x)) _ (index_from_2012 x)
 | .buying,.petition x => fromRule .petition (decision x) _ (agency_findings x)
 | .holdings,.portfolio x => fromRule .portfolio (some (passive x)) _ (just_holding x)
 | .exhibition,.daysHere x => fromRule .daysHere (conventionOnly x) _ (group_at_the_show x)
 | .lessThanYear,.period x => fromRule .period (periodRule x) _ (omit_initial x)
 | .inactive,.period x => fromRule .period (periodRule x) _ (omit_initial x)
 | .inactive,.first x => fromRule .first (initial x) _ (year_after_formation x)
 | .minimumTax,.first x => fromRule .first (initial x) _ (year_after_formation x)
 | .franchise,.ordinaryRate x => fromRule .ordinaryRate (rateFor false x) _ (selected_rate false x)
 | .bankRate,.premiumRate x => fromRule .premiumRate (rateFor true x) _ (selected_rate true x)
 | .lender,.industry x => fromRule .industry (some (classify x)) _ (classified_as x)
 | .franchise,.annual x => fromRule .annual (annualDecision .operating false x) _ (imposed_for_year .operating false x)
 | .operating,.annual x => fromRule .annual (annualDecision .operating true x) _ (imposed_for_year .operating true x)
 | .bank,.annual x => fromRule .annual (annualDecision .bank false x) _ (imposed_for_year .bank false x)
 | .lender,.annual x => fromRule .annual (annualDecision .financing false x) _ (imposed_for_year .financing false x)
 | .lenderPeriod,.annual x => fromRule .annual (annualDecision .financing true x) _ (imposed_for_year .financing true x)
 | .operatingEnd,.ending x => fromRule .ending (onDeparture .operating x) _ (winding_up .operating x)
 | .bank,.ending x => fromRule .ending (onDeparture .bank x) _ (winding_up .bank x)
 | .lenderEnd,.ending x => fromRule .ending (onDeparture .financing x) _ (winding_up .financing x)
 | .minimumTax,.minimum x => fromRule .minimum (some (minimumFor x)) _ (annual_floor x)
 | .minimumTax,.exposure x => fromRule .exposure (endpoints x) _ (obligation_term x)
 | .minimumTax,.organization x => fromRule .organization (some (idAllows x)) _ (can_be_new x)
 | .minimumTax,.cooperative x => fromRule .cooperative (some (suspended x)) _ (five_consecutive_periods x)
 | .minimumTax,.military x => fromRule .military (some (serviceWaived x)) _ (temporary_war_rule x)
 | .minimumTax,.secondYear x => fromRule .secondYear (some (CorpContact.oldRule x)) _ (old_top_up x)
 | .minimumTax,.increase x => fromRule .increase (some (permittedIncrease x)) _ (cap_on_increases x)
 | .specialProperty,.asset x => fromRule .asset (some (substitution x)) _ (interest_retained x)
 | .ordinaryCorrection,.entry x => fromRule .entry (repost .ordinary x) _ (same_days_and_amounts .ordinary x)
 | .lenderCorrection,.entry x => fromRule .entry (repost .finance x) _ (same_days_and_amounts .finance x)
 | .subtract,.entry x => fromRule .entry (repost .wrongChapter x) _ (same_days_and_amounts .wrongChapter x)
 | .remission,.abate x => fromRule .abate (unpaid x) _ (cancellation_restores_qualified_only x)
 | .otherLevies,.levy x => fromRule .levy (replaced x) _ (banks_and_financial x)
 | .receipts,.receipt x => fromRule .receipt (some (officialReceipt x)) _ (must_give_receipt x)
 | .filing,.papers x => fromRule .papers (notice x) _ (secretary_duties x)
 | .lastPeriod,.postFinal x => fromRule .postFinal (canWaiveFollowing x) _ (relief_after_final_year x)
 | .lastPeriod,.periodTax x => fromRule .periodTax (lastCharge x) _ (sunset_of_proration x)
 | .financialLast,.checkDissolution x => fromRule .checkDissolution (some (reviewFinance x)) _ (closing_finance x)
 | .maxRate,.provisional x => fromRule .provisional (trueUp x) _ (maximum_pending_rate x)
 | .advice,.instructions x => fromRule .instructions (some (advise x)) _ (deemed_request_and_duty_to_explain_all_documents x)
 | .source,.income x => fromRule .income (stateIncome x) _ (taxable_state_sources x)
 | .subtract,.offset x => fromRule .offset (some (offsetChapter2 x)) _ (no_duplicate_period x)
 | .shifting,.moveToIncome x => fromRule .moveToIncome (venueFor x) _ (in_year_of_change x)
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
end TaxLaw.EnterpriseLaw
