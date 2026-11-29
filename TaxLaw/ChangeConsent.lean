import TaxLaw.ExportYear
namespace TaxLaw.AccountingYear
open Lean
open SourceReading
open California (Date)

structure Proposal where
  changedPeriod : Bool
  previouslyOnCalendarFallback : Bool
  adoptsAnnual : Option Accounts.Year
  secretaryApproval : Bool
  boardApproval : Bool
  stateInitiated : Bool
  estate : Bool
  previousChangesWithoutBoardApproval : Nat
  differsFromFederal : Bool
  deriving ToJson, FromJson, Repr

def deemed (p : Proposal) := p.previouslyOnCalendarFallback &&
  p.adoptsAnnual.any (fun y => Accounts.eligibleAnnual y && y != .calendar)

def changed (p : Proposal) := p.changedPeriod || deemed p

def estateFree (p : Proposal) := p.estate && p.previousChangesWithoutBoardApproval == 0

def consented (ca corp : Bool) (p : Proposal) :=
  changed p && if ca then p.boardApproval || (!corp && estateFree p) else p.secretaryApproval

theorem permission_required (p : Proposal) (k : changed p) :
    consented false false p = p.secretaryApproval ∧ consented true true p = p.boardApproval ∧
    (consented true false p = true ↔ p.boardApproval ∨
      (p.estate = true ∧ p.previousChangesWithoutBoardApproval = 0)) := by
  simp [consented,k,estateFree]

theorem deemed_change (p : Proposal) (adopts : p.adoptsAnnual = some y)
    (regular : Accounts.eligibleAnnual y) (g : p.previouslyOnCalendarFallback) (other : y ≠ .calendar) :
    changed p = true := by simp [changed,deemed,adopts,g,regular,other]

def permissionUS : Article "US:442" := ⟨direct changed Proposal.secretaryApproval⟩
def permissionCorpCA : Article "CA:24633" := ⟨direct changed Proposal.boardApproval⟩

-- In addition to the ordinary US calendar year, check the specific
-- CA mandates. An F reorganization removes only the partial-existence
-- trigger under §24634(a)(2).
structure ShortFacts where
  company : Bool
  proposal : Proposal
  partYearExistence : Bool
  terminatesByF : Bool
  boardTerminationApplicable : Bool
  federalShortRequired : Bool
  switchWeeks : Bool
  days : Nat
  months : Nat
  deriving FromJson, ToJson, Repr

def short (ca : Bool) (s : ShortFacts) : Accounts.Short :=
  ⟨if s.company then .company else .person, consented ca s.company s.proposal,
   s.partYearExistence && (ca || !(s.company && s.terminatesByF)),
   s.terminatesByF,s.boardTerminationApplicable,s.federalShortRequired,
   s.switchWeeks,s.days,s.months⟩

def mandatedCA (s : ShortFacts) := Accounts.needs true (short true s)

def variance (s : ShortFacts) :=
  s.proposal.stateInitiated || s.proposal.boardApproval ||
    (if s.company then mandatedCA s else s.boardTerminationApplicable)

def sameSatisfied (s : ShortFacts) := !s.proposal.differsFromFederal || variance s

theorem corporation_short (s : ShortFacts) (business : s.company) :
    (mandatedCA s = true ↔ consented true true s.proposal ∨
      (s.partYearExistence ∧ ¬s.terminatesByF) ∨ s.boardTerminationApplicable ∨ s.federalShortRequired) ∧
    (mandatedCA s = true → sameSatisfied s = true) := by
  simp [mandatedCA,sameSatisfied,variance,Accounts.needs,short,business,or_assoc]; grind

theorem personal_jeopardy (s : ShortFacts) (j : s.boardTerminationApplicable) :
    mandatedCA s = true ∧ sameSatisfied s = true := by
  simp [mandatedCA,Accounts.needs,short,sameSatisfied,variance,j]

theorem federal_short_alone (s : ShortFacts) (h : s.federalShortRequired) :
    mandatedCA s = true := by simp [mandatedCA,Accounts.needs,short,h]

/-- The state may require a short return even when the IRS does not.
    Passing this particular conformity test is distinct from obtaining
    the approval required for a voluntary accounting-period change. -/
def companyMatch : Article "CA:24632" := ⟨checked ShortFacts.company variance
  (fun s => !s.proposal.differsFromFederal) (fun _ => true) sameSatisfied
  (by intro x _; cases e : variance x <;> simp [sameSatisfied,e])⟩

def individualMatch : Article "CA:17565" :=
  ⟨direct (fun x : ShortFacts => !x.company) (fun x => (sameSatisfied x,x.federalShortRequired))⟩

-- A change short year fills exactly the days between two full years.
def consecutive (priorEnd newStart : Date) (gap : Interval) :=
  priorEnd.valid && newStart.valid && gap.ordered &&
  civilDay gap.first == civilDay priorEnd+1 && civilDay gap.last+1 == civilDay newStart

theorem between_years (a b : Date) (p : Interval) (ok : consecutive a b p) (d : Nat) :
    (civilDay p.first ≤ d ∧ d ≤ civilDay p.last) ↔ (civilDay a < d ∧ d < civilDay b) := by
  simp only [consecutive,Bool.and_eq_true,beq_iff_eq] at ok; omega

structure Filing where
  treatedAsChange : Bool
  permissionForChangeUS : Bool
  permissionForChangeCA : Bool
  samePeriodRuleSatisfiedCA : Bool
  trigger443a : Bool
  federalMandateAfterAllOverrides : Bool
  triggerCA : Bool
  appendNextUS : Bool
  appendNextCA : Bool
  deriving ToJson, Repr, DecidableEq

def mandates (s : ShortFacts) : Except String Filing := do
  let c := s.proposal
  unless c.adoptsAnnual.all Accounts.eligibleAnnual && !(s.company && c.estate) do
    throw "Check the taxpayer class and annual accounting period"
  if s.days == 0 || s.days ≥ 371 || s.months > 12 then throw "Check the length of the transition"
  let us := short false s
  let ca := short true s
  return ⟨changed c,us.approvedChange,ca.approvedChange,sameSatisfied s,
    Accounts.needs false us,s.federalShortRequired,mandatedCA s,Accounts.scale us == .appendNext, Accounts.scale ca == .appendNext⟩

def stateShort (fedRequired : Bool) : ShortFacts :=
  ⟨true,⟨false,false,none,false,false,false,false,0,true⟩,true,true,false,fedRequired,false,91,3⟩

-- Federal foreign-corporation closing rules and other overrides are
-- reflected in the separate, established federal filing obligation.
theorem continuing_reorganization (s : ShortFacts)
    (company : s.company) (f : s.terminatesByF) :
    (short false s).partYearExistence = false := by simp [short,company,f]

def estateChange (used : Nat) : ShortFacts :=
  ⟨false,⟨false,true,some (.fiscal 8),true,false,false,true,used,false⟩,false,false,false,true,false,243,8⟩

theorem no_global_exemption :
    mandatedCA (stateShort false) = false ∧ mandatedCA (stateShort true) = true ∧
    sameSatisfied (stateShort false) = false ∧ sameSatisfied (stateShort true) = true ∧
    consented true false (estateChange 0).proposal = true ∧
    consented true false (estateChange 1).proposal = false := by decide +kernel
end TaxLaw.AccountingYear
