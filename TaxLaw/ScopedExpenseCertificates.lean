import TaxLaw.AnnualTaxRules
namespace TaxLaw.AnnualTaxLaw
open Lean
open Whole (Specification Draft Approval Certificate)
open Evidence (Anchor)

/-- A local semantics for an entire short provision, with an explicit
    typed domain. External definitions, authority of the snapshot and
    temporal context are inputs. The certificate is relative to this
    semantics. Individual questions for other provisions have no entry. -/
inductive Focus where
  | park
  | tsunami
  | controlled
  | licensed
  | withholding
  | team
  | teamCompany
  | loanAgency
  | fee
  | companyFee
  | medicalRate
  | openSpace
  | easement
  | official
  | services
  | servicesCompany
  | spouses
  | estateYear
  | changeYear
  | outboundTransfer
  | outboundTransferCompany
  | lifeExchange
  | lifeExchangeCompany
  | redemption
  | livestock
  deriving DecidableEq

def Focus.point : Focus → Code × Issue × String
  | .park => (.park,.park,"CA:17202@RTC17202.19925547")
  | .tsunami => (.tsunami,.tsunami,"CA:17206@RTC17206.20101417")
  | .controlled => (.controlled,.scheduled,"US:280E")
  | .licensed => (.licensed,.licensed,"CA:17209@RTC17209.20243419")
  | .withholding => (.withholding,.withholding,"CA:17222@RTC17222.1993318")
  | .team => (.team,.team,"CA:17228@RTC17228.20147921")
  | .teamCompany => (.teamCompany,.team,"CA:24343.8@RTC24343.8.20147922")
  | .loanAgency => (.loanAgency,.loanAgency,"CA:17230@RTC17230.198348829")
  | .fee => (.fee,.fee,"CA:17240@RTC17240.201535913")
  | .companyFee => (.companyFee,.companyFee,"CA:24345.5@RTC24345.5.201535931")
  | .medicalRate => (.medicalRate,.medicalRate,"CA:17241@RTC17241.202523135")
  | .openSpace => (.openSpace,.openSpace,"CA:17275@RTC17275.198348829")
  | .easement => (.easement,.easement,"CA:24441@RTC24441.1977853")
  | .official => (.official,.official,"CA:17286@RTC17286.1983498143")
  | .services => (.services,.services,"CA:17299.8@RTC17299.8.20071561")
  | .servicesCompany => (.servicesCompany,.services,"CA:24447@RTC24447.20071563")
  | .spouses => (.spouses,.spouses,"CA:17555@RTC17555.201650101")
  | .estateYear => (.estateYear,.estateYear,"CA:17556@RTC17556.1983110222")
  | .changeYear => (.changeYear,.changeYear,"US:442")
  | .outboundTransfer => (.outboundTransfer,.outboundTransfer,"CA:17321.1@RTC17321.1.202523146")
  | .outboundTransferCompany => (.outboundTransferCompany,.outboundTransfer,"CA:24454.1@RTC24454.1.2025231103")
  | .lifeExchange => (.lifeExchange,.lifeExchange,"CA:17567@RTC17567.202523156")
  | .lifeExchangeCompany => (.lifeExchangeCompany,.lifeExchange,"CA:24670@RTC24670.2025231113")
  | .redemption => (.redemption,.redemption,"CA:17322@RTC17322.19933111")
  | .livestock => (.livestock,.livestock,"CA:17559@RTC17559.202523153")
def focuses : List Focus :=
  [.park,.tsunami,.controlled,.licensed,.withholding,
    .team,.teamCompany,.loanAgency,.fee,.companyFee,
    .medicalRate,.openSpace,.easement,.official,.services,
    .servicesCompany,.spouses,.estateYear,.changeYear,.outboundTransfer,
    .outboundTransferCompany,.lifeExchange,.lifeExchangeCompany,.redemption,.livestock]

def applyToEvent (r : Focus) (g : Option Bool) (e : Event) : Disposition :=
   consequence ⟨r.point.1,g,.result e⟩

theorem reading_in_context (r : Focus) (g : Option Bool) (e : Event) :
    applyToEvent r g e=match g with
      | none => .review
      | some false => .outside
      | some true => .effect (.result (determine r.point.2.1 e)) := by
  cases g with
  | none => rfl
  | some b => cases b
              · rfl
              · cases r <;> rfl

theorem trigger_override_or_outside (r : Focus) (g : Option Bool) (e : Event) (a : Direction) :
   applyToEvent r g e=.effect (.result a) ↔ g=some true ∧ sanctioned r.point.2.1 e a := by
  rw [reading_in_context,←statutory_triggers_and_overrides]
  cases g with
  | none => simp
  | some b => cases b <;> simp

def expenseSpec (s : Issue) : Specification where
  Case := Option Bool × Event
  Effect := Disposition
  applies := fun x => x.1=some true ∧ eligible s x.2
  exception := fun x => Override x.2.circumstances
  outside := fun x => match x.1 with
     | none => .review
     | some false => .outside
     | some true => .effect (.result .noDirective)
  ordinary := fun x => .effect (.result (s.normal x.2.amount))
  special := fun _ => .effect (.result s.special)

theorem each_event_branch (r : Focus) (g : Option Bool) (e : Event) :
    let p := expenseSpec r.point.2.1
    Rules.Clauses (p.applies (g,e)) (p.exception (g,e)) (p.outside (g,e))
                   (p.ordinary (g,e)) (p.special (g,e)) (applyToEvent r g e) := by
  have f := (statutory_triggers_and_overrides r.point.2.1 e _).mp rfl
  unfold sanctioned at f
  rw [reading_in_context]
  cases g with
  | none => simp [expenseSpec,Rules.Clauses]
  | some b =>
    cases b
    · simp [expenseSpec,Rules.Clauses]
    · simpa [expenseSpec,Rules.Clauses] using f

variable (source : Focus → Paragraphs.Page)
def exactExpenses : Prop := ∀ r, (source r).model.sectionVersion.key=r.point.2.2 ∧
     (source r).model.year=2025 ∧ (source r).body.map Prod.snd=r.point.1.words

def expenseStandard : Approval := fun a y s =>
   ∃ r, a=(source r).model.sectionVersion ∧ a.key=r.point.2.2 ∧ y=2025 ∧
      (source r).model.year=y ∧ (source r).body.map Prod.snd=r.point.1.words ∧
      s=expenseSpec r.point.2.1

def expenseDraft (r : Focus) : Draft where
   sectionVersion := (source r).model.sectionVersion
   year := 2025
   spec := expenseSpec r.point.2.1
   evaluate := fun x => applyToEvent r x.1 x.2
   correct := fun x => each_event_branch r x.1 x.2

def expenseCertificate (src : exactExpenses source) (r : Focus) : Certificate (expenseStandard source) :=
   Whole.attest (expenseDraft source r) ⟨r,rfl,(src r).1,rfl,(src r).2.1,(src r).2.2,rfl⟩

def expenseKeys := focuses.map (fun r => (source r).model.sectionVersion)
def expenseProofs (src : exactExpenses source) := focuses.map (expenseCertificate source src)

theorem only_named_versions (src : exactExpenses source) (k : Anchor) (y : Nat) :
    Whole.approved (expenseProofs source src) k y ↔ y=2025 ∧ k∈expenseKeys source := by
  simp [expenseProofs,Whole.approved,expenseCertificate,Whole.attest,expenseDraft,
        expenseKeys,List.any_eq_true];grind

theorem all_focused_versions (src : exactExpenses source) :
    Whole.complete (expenseKeys source) (expenseProofs source src) 2025 := by
  simp only [Whole.complete,Bool.and_eq_true,List.all_eq_true,only_named_versions]
  exact ⟨rfl,fun _ h=>⟨True.intro,h⟩⟩
end TaxLaw.AnnualTaxLaw
