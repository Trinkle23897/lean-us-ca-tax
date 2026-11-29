import TaxLaw.Incorporation
import TaxLaw.Alimony

namespace TaxLaw.SupportReading
open Incorporation Evidence

def december (ca : Bool) := "December 31, " ++ toString (Alimony.cutoff ca / 10000)

def federalText :=
  "“The amendments made by this section [amending this section and sections 62, 121, 152, 219, 220, 223, 382, 408, 3402, 6724, and 7701 of this title and repealing sections 71, 215, and 682 of this title] shall apply to— “(1) any divorce or separation instrument (as defined in section 71(b)(2) of the Internal Revenue Code of 1986 as in effect before the date of the enactment of this Act [Dec. 22, 2017]) executed after " ++ december false ++
  ", and “(2) any divorce or separation instrument (as so defined) executed on or before such date and modified after such date if the modification expressly provides that the amendments made by this section apply to such modification.”"

def stateText :=
  "(b) Subdivision (a) shall not apply for any divorce or separation instrument executed after " ++ december true ++
  ", or for any divorce or separation instrument executed on or before " ++ december true ++
  ", and modified after that date, if the modification expressly provides that the amendments made by this subdivision apply to such modification."

structure Transition where
  source : Anchor
  origin : String
  words : String
  authority : origin = "/us/pl/115/97/tI/s11051/c"
  text : words = federalText
  lastDay : Alimony.cutoff false = 20181231

/-- Both operative subdivisions, together with their distinct evidence keys.
    External legal scope and recognition of the instrument remain premises. -/
structure Two where
  version : Anchor
  payer : Bool
  base : Adoption
  second : Anchor
  operativeBody : List (String × String)
  regime : base.regime = .individual
  express : base.rule.express2015 = true
  target : base.rule.reference.print = if payer then "Section 215" else "Section 71"
  keys : base.source.key = version.key ++ "/0" ∧ second.key = version.key ++ "/1"
  body : operativeBody = [(base.source.key,base.words),(second.key,stateText)]
  lastDay : Alimony.cutoff true = 20251231

structure Facts where
  context : Context
  agreement : Alimony.Instrument
  payment : Alimony.Payment

def covered (r : Two) (f : Facts) :=
  applies (.adopt r.base) f.context && f.context.operative r.second &&
    f.agreement.executed.stamp ≤ f.payment.day.stamp

def ending (f : Facts) : Bool := !Alimony.old f.agreement true f.payment.day
def disputed (r : Two) (f : Facts) :=
  f.context.higher r.second != some false || exception (.adopt r.base) f.context
def overrides (r : Two) (f : Facts) := disputed r f || ending f
def special (r : Two) (f : Facts) : Effect :=
  if disputed r f then .reviewPriority else .excludedHere
def outcome (r : Two) (f : Facts) :=
  if !covered r f then .outside else
  if overrides r f then special r f else ordinary (.adopt r.base) f.context

theorem full_branches (r : Two) (f : Facts) :
    Rules.Clauses (covered r f) (overrides r f)
      .outside (ordinary (.adopt r.base) f.context) (special r f) (outcome r f) := by
  unfold Rules.Clauses outcome
  cases covered r f <;> cases overrides r f <;> simp

theorem no_legacy_amount (r : Two) (f : Facts) (included : covered r f)
    (clear : disputed r f = false) (expired : ending f) :
    outcome r f = .excludedHere ∧ Alimony.taxable f.agreement true f.payment = 0 := by
  have h : Alimony.old f.agreement true f.payment.day = false := by simpa [ending] using expired
  simp [outcome,overrides,special,included,expired,clear,Alimony.taxable,h]

/-- Agreement dates select the vintage. Eligibility is still a distinct
    legacy §71 computation, including the support-first rule. -/
theorem actual_payment (r : Two) (f : Facts) (day : Nat) (yes : outcome r f = .refer day) :
    day = 20150101 ∧ f.context.confirmedDate = some day ∧
      Alimony.taxable f.agreement true f.payment =
        (if Alimony.eligible f.agreement.document f.payment then Alimony.spousal f.payment else 0) := by
  unfold outcome at yes
  split at yes
  · contradiction
  · split at yes
    · unfold special at yes
      split at yes <;> contradiction
    · rename_i no
      have h : Alimony.old f.agreement true f.payment.day = true := by
        simp [overrides,ending] at no
        exact no.2
      simp [ordinary,specified,r.express] at yes
      simp only [Alimony.taxable,h,Bool.and_true]
      grind

def model (r : Two) : Whole.Specification where
  Case := Facts
  Effect := Effect
  applies := fun f => covered r f
  exception := fun f => overrides r f
  outside := fun _ => .outside
  ordinary := fun f => ordinary (.adopt r.base) f.context
  special := special r

def draft (r : Two) : Whole.Draft :=
  ⟨r.version,2025,model r,outcome r,full_branches r⟩

end TaxLaw.SupportReading
