import TaxLaw.CheckCaliforniaWarrantExpense
import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck California

inductive ClockRecord where
  | delinquent | recordedAbstract (sectionNumber : String) | recordedOrFiledNoticeAt7171
  deriving Repr, DecidableEq, ToJson, FromJson

def abstractCode : Account → String
  | .sales => "6738" | .alcohol => "32362" | .privateRail => "11495"
  | .hazardous => "43412" | .timber => "38523" | _ => ""

def warrantYears (p : Account) : ClockRecord → Nat
  | .delinquent =>
      if p == .privateRail then 4 else if p == .emergencyPhone || p == .energy then 5 else 3
  | .recordedAbstract s => if s != "" && s == abstractCode p then 10 else 0
  | .recordedOrFiledNoticeAt7171 =>
      if p == .emergencyPhone || p == .energy then 0
      else if p == .oil || p == .storage || p == .waste then 3 else 10

def collectionLimit (p : Account) : ClockRecord → Nat → Prop
  | .delinquent, n =>
      (n = 5 ∧ (p = .energy ∨ p = .emergencyPhone)) ∨ (p = .privateRail ∧ n = 4) ∨
      (n = 3 ∧ p ∉ [Account.privateRail,.energy,.emergencyPhone])
  | .recordedAbstract s, n =>
      n = 10 ∧ ((p = .sales ∧ s = "6738") ∨ (p = .alcohol ∧ s = "32362") ∨
                 (p = .privateRail ∧ s = "11495") ∨ (p = .hazardous ∧ s = "43412") ∨
                 (p = .timber ∧ s = "38523"))
  | .recordedOrFiledNoticeAt7171, n =>
      (n = 3 ∧ p ∈ [Account.waste,.oil,.storage]) ∨
      (n = 10 ∧ p ∉ [Account.waste,.oil,.storage,.emergencyPhone,.energy])

theorem warrantClock_agrees (p : Account) (e : ClockRecord) (n : Nat) :
    (warrantYears p e = n ∧ 0 < n) ↔ collectionLimit p e n := by
  cases e with
  | recordedAbstract s => cases p <;> simp [warrantYears,collectionLimit,abstractCode] <;> grind
  | delinquent | recordedOrFiledNoticeAt7171 => simp [warrantYears,collectionLimit]; grind

structure WarrantDates where
  account : Account
  stillOwedCents : Nat
  /-- Latest dates as of issue, separately for each record type. -/
  lastEvents : List (ClockRecord × Date)
  proposedIssue : Date
  deriving Repr, ToJson, FromJson

def clockOpen (p : Account) (d : Date) (e : ClockRecord × Date) : Bool :=
  let n := warrantYears p e.1
  n > 0 && e.2.stamp ≤ d.stamp && d.stamp ≤ (Procedure.months e.2 (12*n)).stamp

def timelyWarrant (p : Account) (d : Date) (e : ClockRecord × Date) : Prop :=
  ∃ years, collectionLimit p e.1 years ∧
    d.stamp ≤ (Procedure.months e.2 (12*years)).stamp ∧ d.stamp ≥ e.2.stamp

theorem warrantTime_agrees (p : Account) (d : Date) (e : ClockRecord × Date) :
    clockOpen p d e = true ↔ timelyWarrant p d e := by
  simp [clockOpen,timelyWarrant,← warrantClock_agrees]; grind

inductive ExecutionMethod where
  | serviceAddressedInNextSection
  | sheriffOrMarshalSameWritLevyAndSale
  | sheriffMarshalOrCHPSameWritLevyAndSale
  | sheriffMarshalOrCHPSameWritLevyAndSaleFiveWorkingDaysToLevyAfterReceipt
  deriving Repr, DecidableEq, ToJson

def executionMethod (p : Account) : ExecutionMethod :=
  if p == .sales then .sheriffMarshalOrCHPSameWritLevyAndSaleFiveWorkingDaysToLevyAfterReceipt
  else if p == .motorFuel then .serviceAddressedInNextSection
  else if p == .feeCollection then .sheriffMarshalOrCHPSameWritLevyAndSale
  else .sheriffOrMarshalSameWritLevyAndSale

def executionMethodLaw (p : Account) : ExecutionMethod → Prop
  | .serviceAddressedInNextSection => p = .motorFuel
  | .sheriffOrMarshalSameWritLevyAndSale => p ∉ [Account.feeCollection,.motorFuel,.sales]
  | .sheriffMarshalOrCHPSameWritLevyAndSale => p = .feeCollection
  | .sheriffMarshalOrCHPSameWritLevyAndSaleFiveWorkingDaysToLevyAfterReceipt => p = .sales

theorem executionMethod_agrees (p : Account) (m : ExecutionMethod) :
    executionMethod p = m ↔ executionMethodLaw p m := by
  cases m <;> simp [executionMethod,executionMethodLaw] <;> grind

structure IssuanceAuthority where
  agencyOrAuthorizedRepresentativeMayCollect : Bool
  mayEnforceLienAlso : Bool
  rulesIfIssued : ExecutionMethod
  deriving Repr, DecidableEq, ToJson

def warrantRun (p : Account) (x : WarrantDates) : Outcome IssuanceAuthority :=
  let available := x.lastEvents.any (clockOpen p x.proposedIssue)
  recordWhen (x.account == p && x.stillOwedCents > 0 && x.proposedIssue.year == 2025)
    (x.proposedIssue.valid && x.lastEvents.all (fun e => e.2.valid)) "Issue and record dates"
    ⟨available,available && p != .energy && p != .emergencyPhone,executionMethod p⟩

def warrantLaw (p : Account) (x : WarrantDates) : Outcome IssuanceAuthority → Prop :=
  recordLaw (p = x.account ∧ x.proposedIssue.year = 2025 ∧ x.stillOwedCents ≠ 0)
    (x.proposedIssue.valid ∧ ∀ e ∈ x.lastEvents, e.2.valid) "Issue and record dates" fun r =>
      (r.agencyOrAuthorizedRepresentativeMayCollect ↔ ∃ e ∈ x.lastEvents, timelyWarrant p x.proposedIssue e) ∧
      (r.mayEnforceLienAlso ↔ r.agencyOrAuthorizedRepresentativeMayCollect ∧ p ≠ .emergencyPhone ∧ p ≠ .energy) ∧
      executionMethodLaw p r.rulesIfIssued

theorem warrant_agrees (p : Account) (x : WarrantDates) (y : Outcome IssuanceAuthority) :
    warrantRun p x = y ↔ warrantLaw p x y := by
  apply record_agrees
  · simp; grind
  · simp
  · rintro ⟨a,b,m⟩
    rw [IssuanceAuthority.mk.injEq,bool_equivalence _ a,bool_equivalence _ b,executionMethod_agrees]
    simp only [Bool.and_eq_true,bne_iff_ne,List.any_eq_true,warrantTime_agrees]
    grind

def oldLien (p : Account) : WarrantDates :=
  ⟨p,7400,[(.delinquent,⟨2017,12,5⟩),(.recordedOrFiledNoticeAt7171,⟨2020,1,5⟩)],⟨2025,12,1⟩⟩

def issueWarrant (p : Account) : Rule :=
  rule (warrantLaw p) (warrantRun p) (warrant_agrees p) (oldLien p)

theorem different_lien_periods :
    warrantRun .waste (oldLien .waste) = .ordinary ⟨false,false,.sheriffOrMarshalSameWritLevyAndSale⟩ ∧
    warrantRun .alcohol (oldLien .alcohol) = .ordinary ⟨true,true,.sheriffOrMarshalSameWritLevyAndSale⟩ ∧
    clockOpen .sales ⟨2025,1,2⟩ (.recordedAbstract "6738",⟨2015,1,2⟩) = true ∧
    clockOpen .sales ⟨2025,1,3⟩ (.recordedAbstract "6738",⟨2015,1,2⟩) = false := by decide +kernel

end TaxLaw.CheckCalifornia
