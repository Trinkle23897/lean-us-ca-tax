import TaxLaw.ShortAmount
namespace TaxLaw.AccountingYear
open Lean
open SourceReading
open California (Date)

structure MixedYear where
  section15 : Option Computation
  deriving Repr, DecidableEq, ToJson

def transitionTax (q : RateChange) : Except String MixedYear := do
  unless q.actualPeriod.ordered && q.namedDate.valid do throw "Check actual dates"
  return ⟨change q⟩

-- These are alternatives within the same section. Prerequisites of
-- each short-period calculation must be established independently.
inductive Inquiry where
  | filing (q : ShortFacts)
  | scaled (q : ReliefClaim)
  | minimum (shortRequired : Bool) (months amti tentativeAnnual : Nat)

inductive Reply where
  | filing (trigger : Bool) (scaleIfRequired : Option Accounts.Scale)
  | scaled (x : Except String Reduction)
  | minimum (x : Option (Nat × Nat))

def appliesTo (companyCA : Bool) : Inquiry → Bool
  | .filing _ => !companyCA
  | .scaled q => if companyCA then q.taxes.ca && q.taxes.company && q.taxes.caChapterTwo
                 else !q.taxes.ca
  | .minimum shortRequired .. => shortRequired

def filing (ca : Bool) (s : ShortFacts) : Reply :=
  let q := short ca s
  let ok := Accounts.needs ca q
  .filing ok (if ok then some (Accounts.scale q) else none)

def amountOrMandate : Inquiry → Reply
  | .filing s => filing false s
  | .scaled q => .scaled (annualize q)
  | .minimum _ m i t => .minimum (tentative m i t)

def annual443 : Article "US:443" := ⟨direct (appliesTo false) amountOrMandate⟩
def chapterTwoShort : Article "CA:24636" := ⟨direct (appliesTo true) amountOrMandate⟩
def chapterTwoFiling : Article "CA:24634" := ⟨direct ShortFacts.company (filing true)⟩

theorem company_short_tax_year (s : ShortFacts) (h : mandatedCA s) :
    filing true s = .filing true (some (Accounts.scale (short true s))) := by
  simp only [mandatedCA] at h
  simp [filing,h]

theorem no_minimum_without_short (ca : Bool) (m a t : Nat) :
    appliesTo ca (.minimum false m a t) = false := rfl

def privateFiling : Article "CA:17552" :=
  ⟨direct (fun t : ShortFacts × Nat × Bool => !t.1.company)
    (fun t => let x := short true t.1
              (filing true t.1,if x.approvedChange && !t.2.2
                 then exemption false false x.months 12 t.2.1 else t.2.1))⟩
-- Statutory delegations are consequences directed to the agencies.
-- They impose no automatic deadline or particular regulation on the filer.
inductive Rulemaking where
  | prescribedWeeks | specialWeeksTerms | substantialDiscChange | shortApplication
  deriving DecidableEq
inductive Office where | secretary | board
  deriving DecidableEq
inductive Power where | may | must
  deriving DecidableEq
inductive Organization where | partnership | sCorp | psc | other
  deriving DecidableEq

def authority (agency : Office) (task : Rulemaking) (party : Organization) : Option Power :=
  match agency, task with
  | _, .prescribedWeeks => some .must
  | .secretary, .specialWeeksTerms => if party == .other then none else some .may
  | .secretary, _ => some .must
  | .board, _ => none

theorem agencies (a : Office) (p : Organization) :
    authority a .prescribedWeeks p = some .must ∧
    authority .secretary .substantialDiscChange p = some .must ∧
    authority .secretary .shortApplication p = some .must ∧
    (authority .secretary .specialWeeksTerms p = some .may ↔ p ≠ .other) := by
  cases a <;> simp [authority]

end TaxLaw.AccountingYear
