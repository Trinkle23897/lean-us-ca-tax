import TaxLaw.PropertyPartnerQuestions
namespace TaxLaw.PropertyPartnerLaw
open Lean
set_option maxHeartbeats 6800000
open ByText (fromRule Deduction pending)
def findRule : Code → Question → Deduction Reply
 | .payIn,.enter x => fromRule .enter (deposit x) _ (basis_after_funding x)
 | .partnerCost,.enter x => fromRule .enter (deposit x) _ (basis_after_funding x)
 | .companyCost,.enter x => fromRule .enter (deposit x) _ (basis_after_funding x)
 | .debts,.enter x => fromRule .enter (deposit x) _ (basis_after_funding x)
 | .payIn,.authority x => fromRule .authority (some (crossBorder x)) _ (regulatory_scope x)
 | .intoFirm,.follow x => fromRule .follow (later false x) _ (from_original_day false x)
 | .intoHands,.follow x => fromRule .follow (later true x) _ (from_original_day true x)
 | .distribute,.assets x => fromRule .assets (payAssets x) _ (balanced x)
 | .distributee,.assets x => fromRule .assets (payAssets x) _ (balanced x)
 | .outside,.assets x => fromRule .assets (payAssets x) _ (balanced x)
 | .distribute,.test x => fromRule .test (liquid x) _ (entity_bands x)
 | .distribute,.tier x => fromRule .tier (traceTier x) _ (under_one_fifth x)
 | .distribute,.exceptions x => fromRule .exceptions (afterExceptions x) _ (exempt_part x)
 | .distribute,.quote x => fromRule .quote (distribute x) _ (only_once x)
 | .outside,.quote x => fromRule .quote (distribute x) _ (only_once x)
 | .contributed,.quote x => fromRule .quote (distribute x) _ (only_once x)
 | .distributee,.twoYears x => fromRule .twoYears (choose x) _ (beyond_two x)
 | .distributee,.stock x => fromRule .stock (some (control x)) _ (cap_then_recognize x)
 | .common,.paid x => fromRule .paid (common x) _ (common_after_distribution x)
 | .common,.pool x => fromRule .pool (some (securitized x)) _ (limited_pool x)
 | .buyer,.pool x => fromRule .pool (some (securitized x)) _ (limited_pool x)
 | .retire,.liquidation x => fromRule .liquidation (leave x) _ (exit_payment x)
 | .contributed,.held x => fromRule .held (recentPart x) _ (in_net_gain x)
 | .contributed,.net x => fromRule .net (some (netted x)) _ (proportionate x)
 | .interestSale,.sale x => fromRule .sale (some (gain false x)) _ (split_price false x)
 | .mixed,.sale x => fromRule .sale (some (gain false x)) _ (split_price false x)
 | .debts,.sale x => fromRule .sale (some (gain false x)) _ (split_price false x)
 | .carve,.sale x => fromRule .sale (some (gain true x)) _ (split_price true x)
 | .notCashIn,.basis x => fromRule .basis (some (purchase x)) _ (origin_for_cost x)
 | .buyer,.adjust x => fromRule .adjust (personal x) _ (only_transferee x)
 | .mixed,.claim x => fromRule .claim (some (claim false x)) _ (rights_and_recapture false x)
 | .carve,.claim x => fromRule .claim (some (claim true x)) _ (rights_and_recapture true x)
 | .mixed,.goods x => fromRule .goods (classify false x) _ (if_both_readings_agree false x)
 | .oldParagraph,.goods x => fromRule .goods (classify true x) _ (if_both_readings_agree true x)
 | .mixed,.swap x => fromRule .swap (some (exchange x)) _ (distribution_exchange x)
 | .mixed,.cap x => fromRule .cap (some (limit false x)) _ (which_ceiling false x)
 | .oldLimit,.cap x => fromRule .cap (some (limit true x)) _ (which_ceiling true x)
 | .mixed,.trace x => fromRule .trace (through x) _ (joint_ownership x)
 | .debts,.debt x => fromRule .debt (some (debt x)) _ (money_or_payment x)
 | .successor,.decedent x => fromRule .decedent (successor x) _ (successor_income x)
 | .ongoing,.standing x => fromRule .standing (election x) _ (per_year x)
 | .sameCharacter,.direction x => fromRule .direction (some (accept x)) _ (same_class x)
 | .sameCharacter,.blocked x => fromRule .blocked (some (delayed x)) _ (blocked_stock x)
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
end TaxLaw.PropertyPartnerLaw
