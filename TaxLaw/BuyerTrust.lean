import TaxLaw.ExtraPayment
namespace TaxLaw.Withheld
open SourceReading Lean

-- §18669. Elapsed civil days from one origin, at the beginning of
-- asOfDay. The 60th day is still available to issue a response.
inductive Clearance where
  | certificate (issued : Nat)
  | claim (issued sent amount : Nat)
  deriving DecidableEq, Repr, ToJson, FromJson

def issueDay : Clearance → Nat
  | .certificate d => d
  | .claim d _ _ => d

structure Transfer where
  payerDisposesBusinessOrSubstantialAssets : Bool
  allOrSubstantiallyAll : Bool
  acquiredDay : Nat
  asOfDay : Nat
  writtenRequestDay : Option Nat
  notice : Option Clearance
  finalAssessmentDay : Option Nat
  fairValue : Nat
  debtIncludingCharges : Nat
  failedTrust : Bool
  paidBySuccessor : Nat
  paidByDeadline : Nat
  deriving Repr, ToJson, FromJson

def cleared (v : Transfer) :=
  v.notice.any (fun n => match n with
    | .certificate _ => true
    | _ => false) ||
  v.writtenRequestDay.any (fun d => d+60 < v.asOfDay &&
    !v.notice.any (fun n => issueDay n ≤ d+60))

structure TrustReport where
  released : Bool
  holdInTrust : Nat
  requiredPayment : Nat
  deadlineDay : Option Nat
  personalExposure : Nat
  enforcementFromDay : Option Nat
  penaltyCents : Nat
  payerUnpaid : Nat
  deriving Repr, DecidableEq, ToJson

def paidDown (v : Transfer) := v.debtIncludingCharges-v.paidBySuccessor
def discharge (v : Transfer) : TrustReport := ⟨true,0,0,none,0,none,0,paidDown v⟩
def uncleared (v : Transfer) : TrustReport :=
  let (payable,due,statementPlus31) := match v.notice with
    | some (.claim _ sent bill) =>
      (min bill v.fairValue,some (max v.acquiredDay (sent+30)),sent+31)
    | _ => if v.writtenRequestDay.isSome then (0,none,0)
           else (v.debtIncludingCharges,some v.acquiredDay,0)
  let late := due.any (fun d => d < v.asOfDay) && v.paidByDeadline < payable
  let didFail := late || v.failedTrust
  let start := max v.acquiredDay (max (v.finalAssessmentDay.getD 0) statementPlus31)
  ⟨false,paidDown v,payable,due,
    if didFail then min v.fairValue v.debtIncludingCharges - v.paidBySuccessor else 0,
    if didFail && v.allOrSubstantiallyAll && due.isSome then some start else none,
    if late then 10*payable else 0,paidDown v⟩

def trustReport (v : Transfer) := if cleared v then discharge v else uncleared v
def transferee : Article "CA:18669" :=
  ⟨checked Transfer.payerDisposesBusinessOrSubstantialAssets cleared uncleared discharge
     trustReport (fun _ _ => rfl)⟩
theorem several_balances (v : Transfer) :
    (trustReport v).payerUnpaid = v.debtIncludingCharges-v.paidBySuccessor ∧
    (trustReport v).personalExposure ≤ v.fairValue := by
  unfold trustReport
  split
  · simp [discharge, paidDown]
  · have cap (f : Bool) :
        (if f then min v.fairValue v.debtIncludingCharges - v.paidBySuccessor else 0) ≤
          v.fairValue := by split <;> omega
    exact ⟨rfl,cap _⟩

theorem late_statement (v : Transfer) (d issued sent bill : Nat)
    (w : v.writtenRequestDay = some d) (n : v.notice = some (.claim issued sent bill))
    (h : d + 60 < issued) (i : issued ≤ v.asOfDay) :
    trustReport v = discharge v := by
  have late : d+60 < v.asOfDay := by omega
  simp [trustReport,cleared,w,n,issueDay,late,show ¬ issued ≤ d+60 by omega]

def acquire (v : Transfer) : Except String TrustReport := do
  if !v.payerDisposesBusinessOrSubstantialAssets || v.acquiredDay > v.asOfDay ||
     v.paidByDeadline > v.paidBySuccessor || v.paidBySuccessor > v.debtIncludingCharges ||
     v.finalAssessmentDay.any (fun d => d > v.asOfDay) ||
     v.writtenRequestDay.any (fun d => d > v.acquiredDay) then
    throw "One disposition by a withholding payer. Confirm business or substantial assets, valid unextended civil deadlines and any prior written request."
  if let some n := v.notice then
    if !v.writtenRequestDay.any (fun d => d ≤ issueDay n) || issueDay n > v.asOfDay then
      throw "Only statements or certificates already issued in response to the request."
    if let .claim issued sent bill := n then
      if issued > sent || sent > v.asOfDay || bill != v.debtIncludingCharges then
        throw "Single uncontested statement for the full fixed balance, mailed or delivered after issuance."
  let r := trustReport v
  if v.paidBySuccessor > r.requiredPayment ||
    (r.deadlineDay.any (fun d => v.asOfDay ≤ d) && v.paidBySuccessor != v.paidByDeadline) then
    throw "Inconsistent successor payments."
  return r
def purchase (issued : Nat) : Transfer :=
  ⟨true,true,49,99,some 0,some (.claim issued 62 70000),none,45000,70000,false,0,0⟩
end TaxLaw.Withheld
