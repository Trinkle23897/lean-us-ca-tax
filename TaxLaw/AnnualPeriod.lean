import TaxLaw.FiscalTransition

namespace TaxLaw.Accounts
open SourceReading Lean
open California (Date)

inductive Year where
  | calendar | fiscal (month : Nat) | weeks (month weekday : Nat) (nearest : Bool)
  | short (first last : Date)
  deriving Repr, ToJson, FromJson, DecidableEq

def eligibleAnnual : Year → Bool
  | .calendar => true
  | .fiscal m => 1 ≤ m && m ≤ 11
  | .weeks m d _ => 1 ≤ m && m ≤ 12 && d < 7
  | .short .. => false

structure Period where
  regularBooks : Bool
  regular : Year
  electedWeeks : Bool
  shortReturn : Option (Date × Date)
  domesticSalesCompanyYear : Option Year
  personalServicesMandate : Bool
  establishedBusinessPurpose : Bool
  elected444 : Option Year

def ordinary (x : Period) : Year :=
  if !x.regularBooks || !eligibleAnnual x.regular then .calendar
  else match x.regular with
    | .weeks .. => if x.electedWeeks then x.regular else .calendar
    | u => u

def period (caCorp : Bool) (x : Period) : Year :=
  if let some (a,b) := x.shortReturn then .short a b
  else if caCorp then ordinary x
  else if let some d := x.domesticSalesCompanyYear then d
  else if let some e := x.elected444 then e
  else if x.personalServicesMandate && !x.establishedBusinessPurpose then .calendar
  else ordinary x

def annualBasis : Article "US:441" := ⟨direct (fun _ => true) (period false)⟩

inductive WhichYears where | preceding | both | current
def years (start : Nat) (first : Bool) :=
  if start < 2000 then WhichYears.preceding else if first then .both else .current
def annualHere : Article "CA:24631" := ⟨direct (fun _ => true)
  (fun q : Period × Nat × Bool => (period true q.1,years q.2.1 q.2.2))⟩

structure Change where
  approved : Bool
  stateInitiated : Bool
  differsFromFederal : Bool
  estate : Bool
  previousUnapprovedChanges : Nat

def same (s : Change) := !s.differsFromFederal || s.stateInitiated || s.approved
def once (s : Change) := s.estate && s.previousUnapprovedChanges == 0
def permission : Article "US:442" := ⟨direct (fun _ => true) Change.approved⟩
def consent : Article "CA:24633" := ⟨permission.rule⟩
def sameYear : Article "CA:24632" := ⟨direct (fun _ => true) same⟩
def matching : Article "CA:17565" := ⟨sameYear.rule⟩
def estatePeriod : Article "CA:17556" := ⟨direct Change.estate once⟩

theorem exception_specific (s : Change) (yes : once s) (d : s.differsFromFederal)
    (k : !s.approved && !s.stateInitiated) :
    same s = false ∧ s.previousUnapprovedChanges = 0 := by
  simp_all [once,same]

/-- Complete disposal of the same interest. Payments are in quarter-dollar
    units. Confirm the historical trigger and federal spreading independently. -/
def transitionSpread (fromFirst : Nat) (spread earlySale firstDisposalOrEarlier : Bool)
    (extra : Nat) :=
  if !spread then (if fromFirst == 0 then 4*extra else 0)
  else if !firstDisposalOrEarlier || fromFirst ≥ 4 then 0
  else if earlySale then (4-fromFirst)*extra else extra

def transitional : Article "CA:24633.5" := ⟨direct (fun x : Bool × Nat × Bool × Bool × Bool × Nat => x.1)
  (fun x => (true,transitionSpread x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2))⟩

inductive Taxpayer where | person | company | specialAnnualException
  deriving DecidableEq
structure Short where
  body : Taxpayer
  approvedChange : Bool
  partYearExistence : Bool
  endsByFReorganization : Bool
  boardJeopardy : Bool
  federalShort : Bool
  change52Weeks : Bool
  days : Nat
  months : Nat

def needs (ca : Bool) (q : Short) :=
  q.approvedChange || (q.partYearExistence && !(ca && q.body == .company && q.endsByFReorganization)) ||
    (ca && (q.boardJeopardy || q.federalShort))

inductive Scale where | appendNext | actual | annual (part whole : Nat)
  deriving DecidableEq
def scale (s : Short) :=
  if !s.approvedChange then Scale.actual
  else if s.change52Weeks && s.days < 7 then .appendNext
  else if s.body == .specialAnnualException then .actual
  else if s.change52Weeks then (if s.days ≥ 359 then .actual else .annual s.days 365)
  else .annual s.months 12

def shortReturn (ca : Bool) := direct (needs ca) (fun s =>
  (scale s,s.approvedChange && s.body == .person,s.months))

def shortFederal : Article "US:443" := ⟨shortReturn false⟩
def personalShort : Article "CA:17552" := ⟨shortReturn true⟩
def companyShort : Article "CA:24634" := ⟨shortReturn true⟩

theorem no_gap (s : Short) (y : s.approvedChange && s.change52Weeks)
    (c : s.body ≠ .specialAnnualException) :
    (s.days < 7 → scale s = .appendNext) ∧
    (7 ≤ s.days → s.days < 359 → scale s = .annual s.days 365) ∧
    (359 ≤ s.days → scale s = .actual) := by
  simp_all [scale]; grind

/-- After offsets and prorated exemptions. Evidence for the 12-month
    taxable period includes the appropriate starting or ending window. -/
structure Relief where
  fractionPart : Nat
  fractionWhole : Nat
  taxOnAnnualizedAfterOffset : Nat
  modifiedShort : Nat
  taxOnModifiedShort : Nat
  modified12 : Nat
  taxOnFull12 : Nat
  endsAtCloseOfShort : Bool
  disposedSubstantiallyAll : Bool
  ceased : Bool
  applicationTimelyAndFullYearEstablished : Bool

def benefit (caCorp : Bool) (x : Relief) :=
  let basic := DRD.ratio x.fractionPart x.fractionWhole x.taxOnAnnualizedAfterOffset
  let ends := x.disposedSubstantiallyAll || (!caCorp && x.ceased)
  let lower := max x.taxOnModifiedShort (DRD.ratio x.modifiedShort x.modified12 x.taxOnFull12)
  (basic,if x.applicationTimelyAndFullYearEstablished && x.endsAtCloseOfShort == ends &&
    x.modified12 > 0 then min basic lower else basic)

def corporationAnnual : Article "CA:24636" :=
  ⟨direct (fun x : Relief => x.fractionPart > 0 && x.fractionPart < x.fractionWhole) (benefit true)⟩

theorem annual_floor (ca : Bool) (x : Relief) (h : x.taxOnModifiedShort ≤ (benefit ca x).1) :
    x.taxOnModifiedShort ≤ (benefit ca x).2 ∧ (benefit ca x).2 ≤ (benefit ca x).1 := by
  unfold benefit at *; dsimp at *; split <;> omega

end TaxLaw.Accounts
