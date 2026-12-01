import TaxLaw.CheckCaliforniaAgency

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

inductive GarnishmentPaper where
  | taxEarningsOrder | requiredRelatedArticle4Document | section706126EmployerReturn | unrelated
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ExchangeParty where
  | governmentEmployer | privateEmployer | employee | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure EarningsExchange where
  account : Account
  counterpartyToAgency : ExchangeParty
  document : GarnishmentPaper
  sentByAgency : Bool
  employerConsents : Option Bool
  deriving Repr, ToJson, FromJson

inductive ElectronicPermission where
  | mayServeUnderArticle4 (overrides : List String)
  | employerConsentRequired
  | mayReceiveUnderArticle4 (overrides : List String)
  deriving Repr, DecidableEq, ToJson

def wageRun (p : Account) (x : EarningsExchange) : Outcome ElectronicPermission :=
  if x.account != p || !(x.counterpartyToAgency == .governmentEmployer ||
                         x.counterpartyToAgency == .privateEmployer) then .outside
  else if x.sentByAgency then
    if x.document == .taxEarningsOrder || x.document == .requiredRelatedArticle4Document then
      match x.employerConsents with
      | none => .needs "Employer consent to electronic service"
      | some false => .special .employerConsentRequired
      | some true => .ordinary (.mayServeUnderArticle4 ["706.071","706.073","706.080","706.101","706.105"])
    else .outside
  else if x.document == .section706126EmployerReturn then
    .ordinary (.mayReceiveUnderArticle4 ["706.071","706.073","706.080","706.101","706.125","706.126"])
  else .outside

def wageLaw (p : Account) (x : EarningsExchange) (y : Outcome ElectronicPermission) : Prop :=
  let employer := p = x.account ∧
    (x.counterpartyToAgency = .governmentEmployer ∨ x.counterpartyToAgency = .privateEmployer)
  let out := employer ∧ x.sentByAgency ∧
    (x.document = .taxEarningsOrder ∨ x.document = .requiredRelatedArticle4Document)
  let reply := employer ∧ ¬x.sentByAgency ∧ x.document = .section706126EmployerReturn
  match y with
  | .outside => ¬out ∧ ¬reply
  | .needs item => out ∧ x.employerConsents = none ∧ item = "Employer consent to electronic service"
  | .special r => out ∧ x.employerConsents = some false ∧ r = .employerConsentRequired
  | .ordinary r =>
    (reply ∧ r = .mayReceiveUnderArticle4 ["706.071","706.073","706.080","706.101","706.125","706.126"]) ∨
    (out ∧ x.employerConsents = some true ∧
      r = .mayServeUnderArticle4 ["706.071","706.073","706.080","706.101","706.105"])

theorem wage_agrees (p : Account) (x : EarningsExchange) (y : Outcome ElectronicPermission) :
    wageRun p x = y ↔ wageLaw p x y := by
  cases y <;> simp [wageRun,wageLaw] <;> grind

def wageService (p : Account) : Rule :=
  rule (wageLaw p) (wageRun p) (wage_agrees p) ⟨p,.privateEmployer,.taxEarningsOrder,true,some true⟩

theorem wage_consent_direction :
    wageRun .income ⟨.income,.governmentEmployer,.taxEarningsOrder,true,some false⟩ =
      .special .employerConsentRequired ∧
    wageRun .sales ⟨.sales,.governmentEmployer,.section706126EmployerReturn,false,none⟩ =
      .ordinary (.mayReceiveUnderArticle4 ["706.071","706.073","706.080","706.101","706.125","706.126"]) := by
  decide +kernel

end TaxLaw.CheckCalifornia
