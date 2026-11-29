import TaxLaw.PurchaserReturn
namespace TaxLaw.PurchaseTax
open Lean
open Returns California

def tableCutoff (taxYear : Nat) : Option Date :=
  if taxYear < 2011 then none else some ⟨taxYear,7,30⟩

theorem by_july (y : Nat) : (tableCutoff y = none ↔ y < 2011) ∧
    (2011 ≤ y → tableCutoff y = some ⟨y,7,30⟩) := by
  unfold tableCutoff; grind

inductive Response where
  | approvedAndNotified | requestedEditsBeforeApproval | neither
  deriving DecidableEq

def reviewForms (r : Response) (workingDaysSinceReceipt : Nat) :=
  r != .neither && workingDaysSinceReceipt ≤ 10

theorem by_ten (r : Response) (d : Nat) :
    reviewForms r d ↔ d ≤ 10 ∧ (r = .approvedAndNotified ∨ r = .requestedEditsBeforeApproval) := by
  cases r <;> simp [reviewForms]

def instructions (under : FiledUnder) (year : Nat) :=
  (year ≥ 2010 && under != .other, year ≥ 2011 && under != .other,
   year ≥ 2017 && under == .personal18501)

theorem form_changes (u : FiledUnder) (y : Nat) :
    let checks := instructions u y
    (checks.1 ↔ u ≠ .other ∧ 2010 ≤ y) ∧
    (checks.2.1 ↔ u ≠ .other ∧ 2011 ≤ y) ∧
    (checks.2.2 ↔ u = .personal18501 ∧ 2017 ≤ y) := by
  simp [instructions,and_comm]

def entry : UseLine → Nat × Option Bool
  | .paidDirect => (0,some true)
  | .owesNone => (0,some false)
  | .positive u => (u,none)

theorem select_box (n : Nat) (cdtfa : Bool) :
    let row := entry (line91 n cdtfa)
    row.1 = n ∧ row.2 = if n = 0 then some cdtfa else none := by
  cases cdtfa <;> cases n <;> simp [line91,entry]

-- Count in civil-day ordinals. The transfer duty covers proceeds
-- actually received plus the required administration information.
def transferDueBy (taxReceived processed : Nat) := max taxReceived processed + 60

theorem proceeds_and_data (t : Timing) (transferOrdinal : Nat)
    (taxTransferred allRequiredInformation : Bool) :
    let deadline := transferDueBy t.taxReceivedOrdinal t.returnProcessedOrdinal
    let complies := taxTransferred && allRequiredInformation && transferOrdinal ≤ deadline
    (deadline ≥ t.taxReceivedOrdinal + 60 ∧ deadline ≥ t.returnProcessedOrdinal + 60) ∧
      (complies ↔ taxTransferred ∧ allRequiredInformation ∧
        (transferOrdinal ≤ t.taxReceivedOrdinal + 60 ∨ transferOrdinal ≤ t.returnProcessedOrdinal + 60)) := by
  simp [transferDueBy, and_assoc]; grind
end TaxLaw.PurchaseTax
