import TaxLaw.MinimumCorpCA

namespace TaxLaw.Alt
open Lean SourceReading

/-- Statutory ranking in §451(b)(3). These predicates include
    certification, required filing/use, and any group rules.
    §56A allows further statements designated by the Secretary. -/
inductive Statement where
  | gaapSEC | gaapAudit | gaapOtherFederal | ifrsForeign | designated | absent
  deriving Repr, ToJson, FromJson, DecidableEq

structure Statements where
  gaapSECRequired : Bool
  gaapAuditedSubstantialUse : Bool
  gaapNontaxFederal : Bool
  ifrsEquivalentAndNoLessStringent : Bool
  secretaryDesignated : Bool
  deriving Repr, ToJson, FromJson

def selectAFS (s : Statements) :=
  if s.gaapSECRequired then Statement.gaapSEC
  else if s.gaapAuditedSubstantialUse then .gaapAudit
  else if s.gaapNontaxFederal then .gaapOtherFederal
  else if s.ifrsEquivalentAndNoLessStringent then .ifrsForeign
  else if s.secretaryDesignated then .designated else .absent

theorem sec_first (s : Statements) (required : s.gaapSECRequired = true) :
    selectAFS s = .gaapSEC := by simp [selectAFS,required]

/-- One accrual-method revenue item, already allocated among
    performance obligations. 'none' means the test has not yet
    been met, or no qualifying statement recognition. -/
def earlier (a b : Option Nat) := match a,b with
  | none,r => r
  | l,none => l
  | some t,some s => some (min t s)

structure Accrual where
  rightFixed : Option Nat
  reasonablyAccurate : Option Nat
  bookRevenueYear : Option Nat
  servicingContract : Bool
  specialMethodOutsidePartVP : Bool
  accruedSolelyByDeathInFinalPeriod : Bool

def allEvents (a : Accrual) : Option Nat := do
  return max (← a.rightFixed) (← a.reasonablyAccurate)

def deemedYear (a : Accrual) :=
  if a.accruedSolelyByDeathInFinalPeriod then none
  else if a.servicingContract then allEvents a else earlier (allEvents a) a.bookRevenueYear

def inclusion : Article "US:451" :=
  ⟨direct (fun a => !a.specialMethodOutsidePartVP) deemedYear⟩

theorem no_later (x : Accrual) (y : Nat) (afs : x.bookRevenueYear = some y)
    (mortgage : x.servicingContract = false) (alive : x.accruedSolelyByDeathInFinalPeriod = false) :
    ∃ n, deemedYear x = some n ∧ n ≤ y := by
  unfold deemedYear; simp [mortgage,alive,afs]
  cases allEvents x <;> simp [earlier, Nat.min_le_right]

inductive Payment where
  | goods | services | designated | rent | insuranceL | finance | thirdPartyWarranty
  | nonresidentWithholding | property83 | otherExcepted | unscheduled
  deriving DecidableEq

def advanceType (exceptionLiftedAndApproved : Bool) : Payment → Bool
  | .goods | .services | .designated => true
  | .unscheduled => false
  | _ => exceptionLiftedAndApproved

def advance (eligible elected ceases secretaryPermits : Bool) (paid bookNow : Nat) :=
  if eligible && elected && (!ceases || secretaryPermits) then
    (min paid bookNow,paid-bookNow) else (paid,0)

theorem advance_once (eligible elected ceases permits : Bool) (paid now : Nat) :
    let r := advance eligible elected ceases permits paid now
    r.1 + r.2 = paid ∧ (ceases = true → permits = false → r.2 = 0) := by
  constructor
  · unfold advance; split <;> simp <;> omega
  · intro closed disallowed; simp [advance,closed,disallowed]

def cropProceedsYear (cash usedToDefer elected : Bool) (receipt destruction : Nat) :=
  if cash && usedToDefer && elected then destruction+1 else receipt

end TaxLaw.Alt
