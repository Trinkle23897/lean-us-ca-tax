import TaxLaw.LiteralCases
namespace TaxLaw.LiteralLaw
open Lean
structure Deduction where
  result : Option Reply
  permits : Reply → Prop
  correct : ∀ e, result = some e ↔ permits e
def pending : Deduction := ⟨none,fun _ => False,by simp⟩
def fromRule {α} (write : α → Reply) (value : Option α) (fits : α → Prop)
    (basis : ∀ y, value = some y ↔ fits y) : Deduction :=
  ⟨value.map write,fun y => ∃ a, fits a ∧ write a = y,by simp [Option.map_eq_some_iff,basis]⟩
def withAnswer {α β} (t : Reading α β) (write : β → Reply) (x : α) :=
  fromRule write (t.run x) (t.Entails x) (t.faithful x)
def specialAsk : Special → Question → Deduction
  | .federalTimes,.taxpayer x =>
     fromRule Reply.taxpayer (taxpayerWindow x) (USClaimTime x) (valid_claim_window x)
  | .federalTimes,.thirdParty x =>
     fromRule Reply.thirdParty (levyWindow x) (TimelyLevy x) (levy_window x)
  | .federalTimes,.mistake x | .refundVoid,.mistake x | .refundInterest,.mistake x | .governmentRecovery,.mistake x =>
     fromRule Reply.mistake (govSuit x) (USRecovery x) (government_recovery x)
  | .civilSuit,.lawsuit x =>
     fromRule Reply.lawsuit (some (usOrders x)) (PartyTerms x) (by simp [correct_orders])
  | .civilSuit,.deficiency x =>
     fromRule Reply.deficiency (stayOrder x) (DeficiencyTerms x) (stay_action x)
  | .civilSuit,.excise x =>
     fromRule Reply.excise (some (eventResult x)) (EventTerms x) (by simp [excise_terms])
  | .civilSuit,.installments x =>
     fromRule Reply.installments (estateOrder x) (EstateTerms x) (estate_remedy x)
  | .civilSuit,.deemed x | .creditDate,.deemed x =>
     fromRule Reply.deemed (deemedPayment x) (DeemedPaid x) (allowed_not_collected x)
  | .incomeAction,.ftbDenial x =>
     fromRule Reply.ftbDenial (incomeClaim x) (IncomeAction x) (income_or_denial x)
  | .residenceSuit,.residence x =>
     fromRule Reply.residence (residenceEffect x) (ResidenceTerms x) (collection_during_appeal x)
  | .ftbTime,.ftbLimit x =>
     fromRule Reply.ftbLimit (ftbLimit x) (IncomeTimely x) (taxable_recovery x)
  | .executorDefinition,.executor x | .executorDuty,.executor x =>
     fromRule Reply.executor (some (estateDuty x)) (DutyTerms x) (by simp [who_pays])
  | .simpleRates,.rate x =>
     fromRule Reply.rate (interestTerms x) (InterestFormula x) (modified_rate x)
  | w,.crossReference q =>
    fromRule Reply.crossReference (reference w q) (fun t => reference w q = some t) (fun _ => Iff.rfl)
  | _,_ => pending
def findRule : Code → Question → Deduction
  | .form w,.form x => withAnswer (formReading w) Reply.form x
  | .prior w,.claim x => withAnswer (priorReading w) Reply.claim x
  | .litigant w,.party x => withAnswer (litigantReading w) Reply.party x
  | .notice w,.when x => withAnswer (noticeReading w) Reply.notice x
  | .silence w,.when x => withAnswer (silentReading w) Reply.waiting x
  | .allocate w,.award x => withAnswer (creditReading w) Reply.award x
  | .accrual w,.interest x => withAnswer (interestReading w) Reply.interest x
  | .prevention w,.process x => withAnswer (preventReading w) Reply.process x
  | .named w,q => specialAsk w q
  | _,_ => pending
def program (law : Code) : Reading Question Reply where
  words := law.words
  run x := (findRule law x).result
  Entails x := (findRule law x).permits
  faithful x := (findRule law x).correct

structure Given where
  rule : Code
  context : Option Bool
  question : Question
  deriving Repr,ToJson,FromJson
abbrev DispositionOnSection := SourceReading.Decision Reply
def consequence (a : Given) : DispositionOnSection :=
  attach (program a.rule) a.context a.question

structure Enrolled (p : Paragraphs.Page) where
  rule : Code
  bound : accountsFor (program rule) p
theorem on_text {p : Paragraphs.Page} (c : Enrolled p) (g : Option Bool) (q : Question) (v : Reply) :
    consequence ⟨c.rule,g,q⟩ = .effect v ↔
      g = some true ∧ p.body.map Prod.snd = c.rule.words ∧ (findRule c.rule q).permits v := by
  have src : p.body.map Prod.snd = c.rule.words := c.bound.1
  simp only [consequence,complete_effect,program,src,true_and]

theorem recovery_begun_after_notice (x : CourtSteps) (r : NoticeResult) :
    consequence ⟨.notice (.waiver 6901),true,.when x⟩ = .effect (.notice r) ↔
       NoticeBasis (.waiver 6901) x r := by
  simp [consequence,complete_effect,program,findRule,withAnswer,fromRule,noticeReading]
end TaxLaw.LiteralLaw
