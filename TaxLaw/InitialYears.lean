import TaxLaw.ExhibitionLedger
namespace TaxLaw.EnterpriseLaw
open Lean
open California (Date)
open CorpContact
-- For a calendar-year corporation with no prior tax periods,
-- a dormant 15 days reaching back into December may preserve
-- first-year treatment the FOLLOWING year.
inductive Registration where
 | neither
 | first2025 (registered : Date)
 | first2024 (registered : Date) (idleToEnd : Bool)
 | continuing
 deriving Repr,ToJson,FromJson,DecidableEq
def last24 : Date := ⟨2024,12,31⟩
def initial : Registration → Option Bool
 | .neither | .continuing => some false
 | .first2025 d => if d.valid && d.year == 2025 then some true else none
 | .first2024 d b => if d.year == 2024 then formationYear ⟨d,last24,b⟩ else none
def CalendarFirst : Registration → Bool → Prop
 | .neither,a | .continuing,a => ¬a
 | .first2025 d,a => d.valid ∧ d.year = 2025 ∧ a
 | .first2024 d b,a => d.year = 2024 ∧ validTerm ⟨d,last24,b⟩ ∧
                        (a ↔ b ∧ civilDay last24 < civilDay d + 15)
theorem year_after_formation (q : Registration) (b : Bool) :
   initial q = some b ↔ CalendarFirst q b := by
  cases q <;> simp [initial,CalendarFirst,first_period,NoChapterTwo] <;> grind
structure PeriodRule where
  actualDays : Nat
  taxCanAttachDespiteShortYear23113 : Bool
  noChapter2Taxes23114 : Bool
  taxableYearsUsedUnder23153eOrF1 : Nat
  deriving Repr,ToJson,DecidableEq
def periodRule (q : Term) := (formationYear q).map fun idle =>
    PeriodRule.mk (duration q) true idle (if idle then 0 else 1)
def ShortReturn (q : Term) (v : PeriodRule) :=
   validTerm q ∧ v.actualDays = duration q ∧ v.taxCanAttachDespiteShortYear23113 ∧
     (v.noChapter2Taxes23114 ↔ NoChapterTwo q) ∧
       v.taxableYearsUsedUnder23153eOrF1 = if v.noChapter2Taxes23114 then 0 else 1
theorem omit_initial (q : Term) (r : PeriodRule) : periodRule q = some r ↔ ShortReturn q r := by
  simp only [periodRule,Option.map_eq_some_iff,first_period,ShortReturn]
  rcases r with ⟨v,p,t,n⟩
  simp;grind
theorem december_boundary :
    initial (.first2024 ⟨2024,12,17⟩ true) = some true ∧
    initial (.first2024 ⟨2024,12,16⟩ true) = some false ∧
    initial (.first2024 ⟨2024,12,17⟩ false) = some false := by decide +kernel
end TaxLaw.EnterpriseLaw
