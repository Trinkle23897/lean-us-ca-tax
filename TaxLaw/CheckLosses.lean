import TaxLaw.CheckAlternatives
import TaxLaw.DamageRules

namespace TaxLaw.CheckLosses
open StatutoryCheck DamageLaw

inductive Provision where
  | federal | stateDisasters | stateWagers
  deriving DecidableEq

/-- Select the operative provisions of §165 separately. Section 70114 of
    P.L. 119-21 changes the wagering cap only after 2025. Section 2(d) of
    P.L. 119-108 changes the disaster deductions starting in 2025. -/
def source : Provision → Question → Code
  | .federal, .gaming _ => .beforeWagers
  | .federal, _ => .losses
  | .stateDisasters, _ => .exceptCA
  | .stateWagers, _ => .wagerCA

def validEvent (state : Bool) (e : Casualty.Loss) : Bool :=
  e.day.valid2025 && !Casualty.conflicting e && !e.assets.isEmpty &&
    (!Casualty.previous state e || Casualty.allowElection state e)

/-- Assets of both spouses on a joint return belong to a single year and
    each casualty has one subtraction even when it damaged several assets. -/
def validYear (state : Bool) (x : YearNet) : Bool :=
  let ids := x.groupedEvents.map Casualty.Loss.identifier
  ids.eraseDups.length == ids.length && x.groupedEvents.all (validEvent state)

def acceptedData (p : Provision) : Question → Bool
  | .personal x => validYear (p == .stateDisasters) x
  | .event x => validEvent (p == .stateDisasters) x
  | .local x => x.yearBeginning == 2025
  | .applyGaming n => n == 2025
  | .worthless x => x.taxYearLastDay.valid && x.taxYearLastDay.year == 2025
  | .customer x => x.2.all (fun h => h.valueHeld ≤ h.outstandingValue)
  | _ => true

/-- An unresolved question (including an invalid earlier-year election)
    does not imply that the taxpayer is legally outside the provision. -/
def missing : Outcome Reply :=
  .needs "Check the loss category, date, declaration, event grouping and election for this provision."

def answer (p : Provision) (q : Question) : Outcome Reply :=
  if acceptedData p q then
    liftAnswer (findRule (source p q) q).result .ordinary missing
  else missing

def permitted : Provision → Question → Reply → Prop
  | .federal, .gaming x, v =>
    v = .gaming (10 * min x.winnings (x.loss + x.otherwiseAllowedRelatedExpense), 0)
  | .stateWagers, .gaming x, v =>
    v = .gaming (10 * min x.winnings x.loss, x.otherwiseAllowedRelatedExpense)
  | .stateWagers, q, v => (findRule .wagerCA q).permits v
  | .stateDisasters, q, v => (findRule .exceptCA q).permits v
  | .federal, q, v => (findRule .losses q).permits v

def reading (p : Provision) (q : Question) (y : Outcome Reply) : Prop :=
  (acceptedData p q ∧ liftLaw (permitted p q) .ordinary missing y) ∨
  (¬acceptedData p q ∧ y = missing)

theorem applicable_editions (p : Provision) (q : Question) (v : Reply) :
    (findRule (source p q) q).result = some v ↔ permitted p q v := by
  cases p
  · cases q <;> try exact (findRule .losses _).correct v
    rename_i x
    have h := (different_caps .tcja x _).mp rfl
    change some (Reply.gaming (capGame .tcja x)) = some v ↔ _
    simp [permitted, h, Nat.min_comm, eq_comm]
  · exact (findRule .exceptCA q).correct v
  · cases q <;> try exact (findRule .wagerCA _).correct v
    rename_i x
    have h := (different_caps .pre2018 x _).mp rfl
    change some (Reply.gaming (capGame .pre2018 x)) = some v ↔ _
    simp [permitted, h, Nat.min_comm, eq_comm]

theorem loss_agrees (p : Provision) (q : Question) (y : Outcome Reply) :
    answer p q = y ↔ reading p q y := by
  have h := lift_agrees _ _ Outcome.ordinary missing y (applicable_editions p q)
  cases e : acceptedData p q <;> simp [answer, reading, e, h, eq_comm]

theorem disaster_net_2025 (x : YearNet) (v : Casualty.Allowed) :
    answer .federal (.personal x) = .ordinary (.personal v) ↔
      validYear false x ∧ AfterGains false x v := by
  change (if validYear false x then Outcome.ordinary (Reply.personal (thisUnit false x)) else missing)
    = .ordinary (.personal v) ↔ _
  by_cases ok : validYear false x <;> simp [missing, ← personal_gains_first, ok]

def losses (p : Provision) : Rule :=
  let sample := if p = .stateWagers then Question.gaming winning else .personal (mixedYear 27000)
  rule (reading p) (answer p) (loss_agrees p) sample

end TaxLaw.CheckLosses
