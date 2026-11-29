import TaxLaw.PublisherElection
namespace TaxLaw.Conditional
open Lean
open California

inductive Product where | newspaper | magazine | otherPeriodical | memberServicesOrPrivileges | other
  deriving DecidableEq, Repr, FromJson, ToJson

structure Receipt where
  receipt : Date
  liabilityStarts : Date
  scheduledEnd : Date
  fromProduct : Product
  directObligationGrossIncludible : Bool
  stockless : Bool
  noMemberEntitledToNetEarnings : Bool
  gross : Nat
  unitsDue : Nat
  dischargedBefore : Nat
  dischargedThisYear : Nat
  exceptionalEndInYear : Bool
  deriving Repr, FromJson, ToJson

-- Use the receipt year identified under §451 or RTC §24661
-- BEFORE applying special timing. These are calendar-year trades.
def shortOption (e : Election) (r : Receipt) :=
  e.immediateShortPermittedAndChosen && ISO.within r.receipt 12 r.scheduledEnd
def periodical (k : Product) := k == .newspaper || k == .magazine || k == .otherPeriodical
def spans (r : Receipt) :=
  r.directObligationGrossIncludible && r.receipt.year < r.scheduledEnd.year
def dues (r : Receipt) :=
  r.fromProduct == .memberServicesOrPrivileges && r.stockless && r.noMemberEntitledToNetEarnings &&
    ISO.within r.liabilityStarts 36 r.scheduledEnd
def qualifies (member : Bool) (r : Receipt) :=
  spans r && (if member then dues r else periodical r.fromProduct)

theorem eligible_subscription (r : Receipt) :
    qualifies false r ↔
      r.directObligationGrossIncludible ∧ r.receipt.year < r.scheduledEnd.year ∧
      (r.fromProduct = .newspaper ∨ r.fromProduct = .magazine ∨ r.fromProduct = .otherPeriodical) := by
  simp [qualifies,spans,periodical]; grind

theorem membership_conditions (r : Receipt) :
    qualifies true r ↔
      spans r ∧ r.fromProduct = .memberServicesOrPrivileges ∧ r.stockless ∧
      r.noMemberEntitledToNetEarnings ∧ ISO.within r.liabilityStarts 36 r.scheduledEnd := by
  simp [qualifies,dues]; grind

-- Equal-value issues (subscriptions) or ratable service periods
-- (dues). Cumulative rounding carries cents/dollars across years.
def earned (r : Receipt) (units : Nat) :=
  min r.gross ((r.gross*units+r.unitsDue/2)/r.unitsDue)
def unreported (r : Receipt) := r.gross-earned r r.dischargedBefore
def current (r : Receipt) :=
  earned r (r.dischargedBefore+r.dischargedThisYear) - earned r r.dischargedBefore

def includeNow (ca : Bool) (r : Receipt) (endsState dissolves : Bool) :=
  if r.exceptionalEndInYear || (if ca then endsState else dissolves) then unreported r else current r

theorem agrees_advance (r : Receipt) (a : Accounts.Advance) (ca : Bool)
    (h : a.liabilityEnds = r.exceptionalEndInYear)
    (past : a.previouslyUnreported = unreported r)
    (due : a.allocableNow = current r)
    (ordinary : a.permittedImmediateIfWithin12 = false) :
    includeNow ca r a.lastYearInStateTax a.diesOrDissolves = Accounts.revenue ca a := by
  simp [includeNow,Accounts.revenue,Accounts.flushBalance,h,past,due,ordinary]

theorem conserved (r : Receipt) (ca leave dies : Bool) :
    let tax := includeNow ca r leave dies
    let past := earned r r.dischargedBefore
    past+tax+(unreported r-tax) = r.gross ∧
      (r.exceptionalEndInYear → past+tax = r.gross) := by
  simp only [includeNow,unreported,current,earned]
  grind

inductive Path where
  | ordinary | earlierConsistentMethod | electiveShort | spreadOrAccelerate
  deriving Repr, ToJson, DecidableEq

-- The earlier consistent-method authority belongs to subscription
-- income and does not allow mixing the grandfathered and new methods.
def how (ca member : Bool) (e : Election) (r : Receipt) (year : Nat) : Path :=
  if !qualifies member r then .ordinary else
  if !member && e.maintainingPreStatuteMethod then .earlierConsistentMethod else
  if !coverage ca e r.receipt.year year then .ordinary else
  if shortOption e r then .electiveShort else .spreadOrAccelerate

theorem legacy_or_short (ca : Bool) (e : Election) (r : Receipt) (y : Nat)
    (p : qualifies false r) :
    (e.maintainingPreStatuteMethod → how ca false e r y = .earlierConsistentMethod) ∧
    (how ca false e r y = .electiveShort ↔ e.maintainingPreStatuteMethod = false ∧
      coverage ca e r.receipt.year y ∧ e.immediateShortPermittedAndChosen ∧
      ISO.within r.receipt 12 r.scheduledEnd) := by
  simp [how,p,shortOption]; grind
end TaxLaw.Conditional
