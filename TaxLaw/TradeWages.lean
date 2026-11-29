import TaxLaw.TradeSources
namespace TaxLaw.TradeParts
open Lean
-- Reg. §1.199A-2(b). Apply the correction to an amount, not
-- to the net of increases and decreases on unrelated W-2s.
structure Correction where
  amount : Nat
  daysAfterItsOwnExtendedDue : Nat
  deriving Repr, FromJson, ToJson

def adjusted (old : Nat) (c : Correction) :=
  if c.daysAfterItsOwnExtendedDue ≤ 60 then c.amount else min old c.amount
def filed (old originalDelay : Nat) (correction : Option Correction) :=
  QBI.wages true originalDelay ((correction.map (adjusted old)).getD old)

theorem late_changes (w z early late : Nat) (within : early ≤ 60) (after : 60 < late) :
    filed w late (some ⟨z,early⟩) = 0 ∧
    filed w early (some ⟨z,early⟩) = z ∧
    (z ≥ w → filed w early (some ⟨z,late⟩) = w) ∧
    (z ≤ w → filed w early (some ⟨z,late⟩) = z) := by
  simp [filed,QBI.wages,adjusted,within,show ¬ late ≤ 60 by omega]; omega

-- Each line is a separate payroll amount. Its allocation by actual
-- employer on acquiring or selling a business must be established
-- from employment records. A payroll agent's name in box c is not
-- a second employee relationship for the same work.
structure Period where
  first : California.Date
  last : California.Date
  shortYear : Bool
  actualEmployer : Nat
  deriving Repr, ToJson, FromJson

structure PayrollLine where
  actualEmployerDuringWork : Nat
  paidDeferredOrContributed : California.Date
  employeeOrOfficerAndAllocable : Bool
  wages6051a3or8 : Bool
  excluded3401a8InPR : Bool
  allPuertoRicoQBITaxedAndWagesDocumented : Bool
  ssaOrRequiredPRReportFiled : Bool
  reported : Nat
  daysAfterDueWithExtension : Nat
  correction? : Option Correction
  deriving Repr, ToJson, FromJson

def inYear (y : Period) (d : California.Date) :=
  let dec := d.year*10000+1231
  let test := if y.shortYear then d.stamp else dec
  let hasDecember : Bool := y.first.year*10000+1231 ≤ y.last.stamp
  let applicableYear := !y.shortYear || !hasDecember || dec ≤ y.last.stamp
  applicableYear && y.first.valid && y.last.valid && d.valid && y.first.stamp ≤ test && test ≤ y.last.stamp

def permitted (x : PayrollLine) :=
  x.wages6051a3or8 || (x.excluded3401a8InPR && x.allPuertoRicoQBITaxedAndWagesDocumented)

def accepted (y : Period) (x : PayrollLine) :=
  if inYear y x.paidDeferredOrContributed &&
    x.employeeOrOfficerAndAllocable && x.actualEmployerDuringWork == y.actualEmployer &&
    permitted x && x.ssaOrRequiredPRReportFiled then
      filed x.reported x.daysAfterDueWithExtension x.correction?
  else 0

theorem paid_once (s b : Period) (w : PayrollLine) (change : s.actualEmployer ≠ b.actualEmployer) :
    accepted s w = 0 ∨ accepted b w = 0 := by
  simp [accepted]; grind

theorem short_period (s : Period) (w : PayrollLine) (short : s.shortYear) (paid : accepted s w > 0) :
    s.first.stamp ≤ w.paidDeferredOrContributed.stamp ∧
    w.paidDeferredOrContributed.stamp ≤ s.last.stamp ∧
    (w.wages6051a3or8 = false → w.excluded3401a8InPR ∧ w.allPuertoRicoQBITaxedAndWagesDocumented) := by
  simp [accepted,inYear,short,permitted] at paid; grind

def year2025 : Period := ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,false,1⟩
def wageLine (old next delay : Nat) : PayrollLine :=
  ⟨1,⟨2025,8,14⟩,true,true,false,false,true,old,0,some ⟨next,delay⟩⟩
end TaxLaw.TradeParts
