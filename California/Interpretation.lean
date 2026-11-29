import California.Year
import California.Code

namespace California.Construction

/-! A presumed meaning can only be used after checking for express
    exceptions and contrary context. Section titles have no legal weight. -/

inductive Modal where
  | duty | permission
  deriving DecidableEq, Repr

-- RTC 5 16
def modal (verb : String) (ordinaryContext : Bool) : Option Modal :=
  if !ordinaryContext then none
  else if verb == "shall" then some .duty
  else if verb == "may" then some .permission
  else none

-- RTC 7
def delegationPermitted (authorizedDeputyOrAgent personalPerformanceRequired : Bool) :=
  authorizedDeputyOrAgent && !personalPerformanceRequired

/-- §10 supplies a default after establishing that the context names no
    other statute. A parser's inability to extract a name is insufficient. -/
-- RTC 5 10
def presumedCode (other : Option String) (contextReviewed : Bool) : Option String :=
  if contextReviewed then some (other.getD "RTC") else none

inductive Tense where
  | past | present | future
  deriving DecidableEq

-- RTC 11
def tenseIncludes (written candidate : Tense) :=
  written == candidate || written == .present || (written == .future && candidate == .present)

-- RTC 34
def transferMisdirectedTax (identified localResolution timelyTreated claimsHandled : Bool) :=
  identified && localResolution && timelyTreated && claimsHandled

-- RTC 36
def registeredMailSatisfied (registered certified : Bool) := registered || certified

/-- The general rule incorporates amendments. PIT and corporation tax use
    a specific federal vintage under §§17024.5 and 23051.5(a), subject to
    express changes. This is the date table, not a rule that all federal
    provisions on that date apply. -/
-- RTC 17024.5 23051.5
def specifiedDate (taxYearStart : Nat) : Option Date :=
  let t := taxYearStart
  if t < 1983 then none else if t = 1983 then some ⟨1983,1,15⟩ else
  let vintage :=
    if t ≥ 2025 then 2025 else if t ≥ 2015 then 2015 else if t ≥ 2010 then 2009 else
    if t ≥ 2005 then 2005 else if t ≥ 2002 then 2001 else if t ≥ 1998 then 1998 else
    if t ≥ 1997 then 1997 else if t ≥ 1993 then 1993 else if t = 1988 then 1987 else t
  some ⟨vintage,1,1⟩

theorem vintage_step :
    specifiedDate 2024 = some ⟨2015,1,1⟩ ∧ specifiedDate 2025 = some ⟨2025,1,1⟩ := by
  decide +kernel

/-- §6 illustrated for direct adoption decisions. -/
theorem heading_irrelevant (v : Code.Version) (h : String) (active : Bool) (irc : String) :
    Code.ircDecision {v with heading := h} active irc = Code.ircDecision v active irc := by rfl

theorem unreviewed_not_inferred (other : Option String) : presumedCode other false = none := rfl

end California.Construction
