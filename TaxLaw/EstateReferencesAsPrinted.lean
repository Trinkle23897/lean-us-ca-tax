import TaxLaw.FiduciaryRules
namespace TaxLaw.FiduciaryLaw
open Lean
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence (ask c q) = .effect v
theorem entered (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).result = some v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,library,ByText.Group.program,(findRule c q).correct v]
theorem liftRule {α : Type} (ctor : α → Reply) {v : α} {r : Option α}
   (ok : r = some v) : r.map ctor = some (ctor v) := by rw [ok];rfl

def Omission.rule : Omission → Code
 | .personal => .stateDeduction
 | .settlement => .noAlaska
 | .offshore => .foreignCA
 | .minimum => .applyJ

def Omission.description : Omission → String
 | .personal => "deduction for personal exemption"
 | .settlement => "tax treatment of electing Alaska Native Settlement Trusts"
 | .offshore => "recognition of gain on certain transfers to certain foreign trusts and estates"
 | .minimum => "the ten thousand-dollar ($10,000) minimum benefit"

def Omission.cite (r : Omission) :=
  toString r.reference.1 ++ String.join (r.reference.2.map fun s => "("++s++")")

def Omission.sentence (r : Omission) :=
  "Section " ++ r.cite ++ " of the Internal Revenue Code, relating to " ++ r.description ++
    if r = .minimum then ", does not apply." else ", shall not apply."

def subchapterJ :=
  "(a) Subchapter J of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to estates, trusts, beneficiaries, and decedents, shall apply, except as otherwise provided."

theorem exclusion_as_printed (o : Omission) :
  o.rule.words = if o = .minimum then [subchapterJ, "(b) " ++ o.sentence] else [o.sentence] := by
  cases o <;> decide +kernel

/-- The path rendered in the RTC text is the one used by the
    registered rule, including unknown and inapplicable editions. -/
theorem text_to_exclusion (o : Omission) (p : FederalPoint) (g : Option Bool) (v : Bool) :
   consequence ⟨o.rule,g,.excludeJ p⟩ = .effect (.excludeJ v) ↔
      g=some true ∧ (v ↔ Removes o p) := by
  cases g with
  | none => change (.review : Disposition) = _ ↔ _; simp
  | some b =>
    cases b
    · change (.outside : Disposition) = _ ↔ _; simp
    simp only [true_and]
    change Gives o.rule (.excludeJ p) (.excludeJ v) ↔ _
    rw [entered,←all_descendants]
    have h : (findRule o.rule (.excludeJ p)).result=some (.excludeJ (excludesJ o p)) :=
      by cases o <;> rfl
    rw [h];simp

theorem whole_calendar_year (x : CalendarFacts) (b : Bool) :
   Code.calendar.words =
    ["For purposes of this subtitle, the taxable year of any trust shall be the calendar year.",
     "Subsection (a) shall not apply to a trust exempt from taxation under section 501(a) or to a trust described in section 4947(a)(1)."] ∧
    (Gives .calendar (.year x) (.year b) ↔
      (b ↔ x.isTrustForSubtitleA ∧ ¬x.exempt501a ∧ ¬x.nonexemptCharitable4947a1)) := by
  refine ⟨rfl,?_⟩
  rw [entered,←trust_year_exceptions]
  change some (Reply.year (mandated x)) = some (.year b) ↔ _
  simp

theorem minimum_requires_federal_rule (t : DeathTax) (u c : Forgiveness)
    (s : years692 t.when = some .chapter1ExceptReserved)
    (federal : reliefAmount false t = some u) (state : reliefAmount true t = some c) :
    Gives .victim (.relief t) (.relief u) ∧ Gives .applyJ (.relief t) (.relief c) ∧
    c.deemedPayment=0 ∧ c.taxNotImposed=u.taxNotImposed := by
  refine ⟨(entered ..).mpr (liftRule .relief federal),(entered ..).mpr (liftRule .relief state),?_⟩
  simp [reliefAmount,s] at federal state
  grind
end TaxLaw.FiduciaryLaw
