import TaxLaw.ServicesCalendar
namespace TaxLaw.AccountingYear
open Lean
open SourceReading
open Accounts (Year)

structure Holder where
  period : Year
  combinedVotes : Nat
  deriving ToJson, FromJson, Repr, DecidableEq

-- Combine holders with the same annual period and all voting classes.
def votes (year : Year) (hs : List Holder) :=
  (hs.map (fun h => if h.period == year then h.combinedVotes else 0)).sum

def topPeriod (hs : List Holder) (y : Year) :=
  votes y hs > 0 && hs.all (fun g => votes g.period hs ≤ votes y hs)

theorem tie_permitted (hs : List Holder) (a b : Year) (tie : votes a hs = votes b hs) :
    topPeriod hs a = topPeriod hs b := by simp only [topPeriod,tie]

structure Export where
  allClassesAndPeriodsEstablished : Bool
  previouslyDetermined : Option Year
  substantialChangeUnderRegulations : Bool
  holders : List Holder
  chosen : Year
  deriving FromJson, ToJson, Repr

structure VoteReport where
  year : Year
  reconsidered : Bool
  selectedVotes : Option Nat
  deriving Repr, ToJson, DecidableEq

def disc (s : Export) : Except String VoteReport := do
  if let some y := s.previouslyDetermined then
    unless Accounts.eligibleAnnual y do throw "Invalid prior annual period"
    if !s.substantialChangeUnderRegulations then return ⟨y,false,none⟩
  unless s.allClassesAndPeriodsEstablished && s.holders.all (fun a => Accounts.eligibleAnnual a.period)
      && topPeriod s.holders s.chosen do
    throw "Use a qualifying period with the greatest combined voting power"
  return ⟨s.chosen,true,some (votes s.chosen s.holders)⟩

theorem no_minority_selection (hs : List Holder) (y : Year) (t : topPeriod hs y) :
    votes y hs > 0 ∧ ∀ h ∈ hs, votes h.period hs ≤ votes y hs := by
  simpa [topPeriod] using t

def exporters (choice : Bool) (recompute : Bool) : Export :=
  ⟨true,some (.fiscal 4),recompute,
    [⟨.calendar,36⟩,⟨.fiscal 3,19⟩,⟨.fiscal 4,28⟩,⟨.fiscal 3,17⟩],
    if choice then .fiscal 3 else .calendar⟩

theorem voting_classes :
    (disc (exporters true true)).toOption = some ⟨.fiscal 3,true,some 36⟩ ∧
    (disc (exporters false true)).toOption = some ⟨.calendar,true,some 36⟩ ∧
    (disc (exporters false false)).toOption = some ⟨.fiscal 4,false,none⟩ := by decide +kernel

-- The statutory definitions of annual period, calendar and fiscal year
-- are shared, while the special company mandates differ.
theorem ordinary_basis (q : Accounts.Period) :
    (!q.regularBooks || !Accounts.eligibleAnnual q.regular → Accounts.ordinary q = .calendar) ∧
    (q.regularBooks → Accounts.eligibleAnnual q.regular → q.electedWeeks → Accounts.ordinary q = q.regular) := by
  simp [Accounts.ordinary]; grind

theorem short_basis (q : Accounts.Period) (a b : California.Date) (h : q.shortReturn = some (a,b)) :
    forFederal q = .short a b ∧ Accounts.period true q = .short a b := by
  simp [forFederal,Accounts.period,h]

theorem state_transition (y : Nat) (first : Bool) :
    (y < 2000 → Accounts.years y first = .preceding) ∧
    (2000 ≤ y → first → Accounts.years y first = .both) ∧
    (2000 ≤ y → !first → Accounts.years y first = .current) := by
  simp [Accounts.years]; grind

def taxableYear : Article "US:441" :=
  ⟨checked (fun _ => true)
    (fun x : Accounts.Period => x.shortReturn.isNone && x.domesticSalesCompanyYear.isNone &&
      x.personalServicesMandate)
    (Accounts.period false) forPSC forFederal (by intro x _; rfl)⟩
end TaxLaw.AccountingYear
