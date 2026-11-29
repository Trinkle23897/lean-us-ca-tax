import TaxLaw.ReceiptVersions
import TaxLaw.PublicGrants
namespace TaxLaw.ExclusionLaw
open Lean
open Aid
-- Only time restrictions in the designated section are tested.
-- An application must separately establish the program, receipt,
-- law in force and tax year. Repeal is a distinct event.
inductive Window where
  | allYears
  | beforeReceipt (day : Nat)
  | sinceYear (day : Nat)
  | yearStarting (first excluded : Nat)
  deriving DecidableEq,Repr,ToJson
def interval (firm : Bool) : Program → Window
  | .guaranteedPilotWic18997 => .beforeReceipt 20260701
  | .wic8161 => .beforeReceipt 20270101
  | .waterArpa | .arrearageArpa => .yearStarting 20210101 20260101
  | .arrearage2022 | .publicWaterOrGovernmentTurf | .college32527a3G => .yearStarting 20220101 20270101
  | .postsecondaryCares3504Or18004 | .postsecondaryCAA314Or277 | .postsecondaryARPA2003 =>
      .yearStarting 20200101 20280101
  | .nonresidentAlienAgent18537c => .sinceYear 20210101
  | .HOPEdepositAndReturns | .HOPEwithdrawByEligibleYouth => .sinceYear 20230101
  | .californiaAB110of1999 => .sinceYear 19990101
  | .osbaMicro => .yearStarting (if firm then 20200901 else 20200101) 20250101
  | .osbaExec182 | .osba1210083 => .yearStarting 20200101 20300101
  | .osbaVenues => .yearStarting 20200901 20300101
  | .osbaSickLeave => .yearStarting 20210101 20300101
  | .pppCover7A | .pppSecondDraw | .eidlGrant | .targetedEIDL | .venue9009a => .sinceYear 20190101
  | .restaurant9009c => .sinceYear 20200101
  | .elective6417 | .transfer6418 => .yearStarting 20260101 20310101
  | _ => .allYears
def During (y r : Nat) : Window → Prop
  | .allYears => True
  | .beforeReceipt e => r<e
  | .sinceYear n => n≤y
  | .yearStarting n e => n≤y ∧ y<e
theorem applicable_window (firm : Bool) (x : Grant) :
  period firm x ↔ During x.start.stamp x.received.stamp (interval firm x.program) := by
  cases h : x.program <;> simp [period,within,h,interval,During]

-- Distinguish established facts outside the dates from unsupported
-- or incomplete facts. Qualification for ancillary deductions is
-- independent of excluding the principal.
inductive Paid where
  | outsidePeriod
  | underRule (actual : Treatment)
  deriving Repr,DecidableEq,ToJson
structure ProgramReceipt where
  payment : Grant
  yearEnd : California.Date
  deriving Repr,ToJson,FromJson
def checkDates (p : ProgramReceipt) :=
 p.payment.start.valid && p.yearEnd.valid && p.payment.received.valid &&
 p.payment.start.stamp ≤ p.payment.received.stamp && p.payment.received.stamp ≤ p.yearEnd.stamp
def contribution (firm : Bool) (allowed : List Program) (p : ProgramReceipt) : Option Paid :=
 let x := p.payment
 if !checkDates p || !x.evidence || !allowed.contains x.program then none
 else some (if period firm x then .underRule (treatment x) else .outsidePeriod)
def Amount (firm : Bool) (allowed : List Program) (p : ProgramReceipt) (v : Paid) : Prop :=
 let g := p.payment
 checkDates p ∧ g.evidence ∧ g.program ∈ allowed ∧
 match v with
 | .outsidePeriod => ¬During g.start.stamp g.received.stamp (interval firm g.program)
 | .underRule t =>
     During g.start.stamp g.received.stamp (interval firm g.program) ∧
     (if g.program = .ray103c10 then t.excluded=none else t.excluded=some g.amount) ∧
     t.supplementary=additional g
theorem authorized_program (firm : Bool) (allowed : List Program) (p : ProgramReceipt) (v : Paid) :
 contribution firm allowed p = some v ↔ Amount firm allowed p v := by
 have h := applicable_window firm p.payment
 cases v
 · simp [contribution,Amount];grind
 · rename_i t
   cases t;simp [contribution,Amount,treatment];grind
def publicGrant (program : Program) (year : Nat) : ProgramReceipt :=
 ⟨{program:=program,evidence:=true,start:=⟨year,1,1⟩,received:=⟨year,6,30⟩,amount:=41000},⟨year,12,31⟩⟩
end TaxLaw.ExclusionLaw
