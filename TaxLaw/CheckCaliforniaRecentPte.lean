import TaxLaw.CheckCaliforniaCalendarPowers
import TaxLaw.ElectionByPeriod

namespace TaxLaw.CheckCalifornia.Recent
open Lean StatutoryCheck

open California (Date)
open PassThrough PteLedger

/-- Public Law 119-21 §70120 extended §164(b)(6) on July 4, 2025.
    No repeal has been identified for this snapshot. -/
structure Event164 where
  startYear : Nat
  subsequentFederalRepeal : Option Date
  deriving Repr, ToJson, FromJson

def years (x : Event164) : Outcome (Bool × Date × Date) :=
  let d := x.subsequentFederalRepeal
  recordWhen true (d.all (fun a => a.valid && a.stamp > 20251231))
    "Supply a post-2025 federal repeal date or none."
    (active true x.startYear true d,partRepeal true d,creditRepeal true)

def yearsLaw (x : Event164) :=
  recordLaw True (∀ d, x.subsequentFederalRepeal = some d → d.valid ∧ 20251231 < d.stamp)
    "Supply a post-2025 federal repeal date or none." fun (v : Bool × Date × Date) =>
    (v.1 ↔ 2026 ≤ x.startYear ∧ x.startYear < 2031 ∧
      (∀ d, x.subsequentFederalRepeal = some d → x.startYear < d.year+1)) ∧
    ((∃ d, x.subsequentFederalRepeal = some d ∧ d.stamp < 20311201 ∧ v.2.1 = ⟨d.year+1,12,1⟩) ∨
     ((∀ d, x.subsequentFederalRepeal = some d → d.stamp ≥ 20311201) ∧ v.2.1 = ⟨2031,12,1⟩)) ∧
    v.2.2 = ⟨2032,12,1⟩

theorem years_agree (x : Event164) (y : Outcome (Bool × Date × Date)) :
    years x = y ↔ yearsLaw x y := by
  apply record_agrees
  · simp
  · cases x.subsequentFederalRepeal <;> simp
  · rintro ⟨a,b,c⟩
    simp only [Prod.mk.injEq]
    rw [bool_equivalence _ a,may_elect_in_year]
    cases x.subsequentFederalRepeal <;>
      simp [partRepeal,start,baseRepeal,creditRepeal,StateOwner.lastYear,Date.stamp] <;> grind

def window : Rule := StatutoryCheck.rule yearsLaw years years_agree ⟨2025,none⟩

structure EntityFacts where
  period : AccountingYear.Interval
  tax : EntityElection
  otherTaxAndFees : Nat
  selectedMemberIndex : Nat
  netTaxAtCreditTurn : Nat
  payableAfterAllCredits : Nat
  deriving Repr, ToJson, FromJson

/-- Filer supplies an ordinary calendar, short or fiscal entity period and
    CA amounts for calendar-year owners. Derive which law and year control. -/
def prepared (x : EntityFacts) : Annual :=
  let a := x.period.first.year
  ⟨x.period,true,true,a != x.period.last.year,a ≥ 2026,true,none,true,true,true,
    x.tax,x.otherTaxAndFees,false⟩

structure Transition where
  part1041Applies : Bool
  entityQualified : Bool
  annual : Summary
  usedBySelectedMember : Nat
  unusedBySelectedMember : Nat
  lastCarryYear : Nat
  netForOtherStateCredit : Nat
  deriving Repr, DecidableEq, ToJson

def entitlement (x : EntityFacts) (a : Summary) :=
  (a.result.byOwner[x.selectedMemberIndex]?.map StateOwner.Credit.allowable).getD 0

def transition (x : EntityFacts) (a : Summary) : Transition :=
  let award := entitlement x a
  let used := min x.netTaxAtCreditTurn award
  ⟨(prepared x).laterPart,MembersLaw.classOfEntity x.tax,a,used,award - used,
   a.shareYearIfQualified+5,x.payableAfterAllCredits+used⟩

def balanceLaw (x : EntityFacts) (a : Summary) (r : Transition) : Prop :=
  (r.part1041Applies ↔ 2025 < x.period.first.year) ∧
  r.entityQualified = MembersLaw.classOfEntity x.tax ∧ r.annual = a ∧
  r.usedBySelectedMember + r.unusedBySelectedMember = entitlement x a ∧
  r.usedBySelectedMember ≤ x.netTaxAtCreditTurn ∧
  (r.unusedBySelectedMember ≠ 0 → r.usedBySelectedMember = x.netTaxAtCreditTurn) ∧
  r.lastCarryYear = 5 + a.shareYearIfQualified ∧
  r.netForOtherStateCredit = r.usedBySelectedMember + x.payableAfterAllCredits

theorem transition_agrees (x : EntityFacts) (a : Summary) (r : Transition) :
    transition x a = r ↔ balanceLaw x a r := by
  rcases r with ⟨p,e,s,b,u,l,n⟩
  simp only [transition,balanceLaw,Transition.mk.injEq,prepared]
  rw [bool_equivalence _ p]; simp; grind

def missingEntity := "Check the taxable period, listed owners, selected member and payment reduction."

def currentRun (x : EntityFacts) : Outcome Transition :=
  let a := prepared x
  if x.period.first.year < 2025 || x.period.first.year > 2030 then .outside
  else if x.selectedMemberIndex ≥ x.tax.members.length then .needs missingEntity
  else match MembersLaw.electPeriod a.laterPart a with
    | some s => .ordinary (transition x s)
    | none => .needs missingEntity

def inTransition (x : EntityFacts) : Prop := 2025 ≤ x.period.first.year ∧ x.period.first.year ≤ 2030

def hasLedger (x : EntityFacts) (s : Summary) : Prop :=
  MembersLaw.ElectedPeriod (prepared x).laterPart (prepared x) s ∧
    x.selectedMemberIndex < x.tax.members.length

def currentLaw (x : EntityFacts) : Outcome Transition → Prop
  | .outside => ¬inTransition x
  | .needs m => inTransition x ∧ (∀ s, ¬hasLedger x s) ∧ m = missingEntity
  | .ordinary r => inTransition x ∧ ∃ s, hasLedger x s ∧ balanceLaw x s r
  | .special _ => False

theorem pte_agrees (x : EntityFacts) (y : Outcome Transition) :
    currentRun x = y ↔ currentLaw x y := by
  have law (s : Summary) : hasLedger x s ↔
      MembersLaw.electPeriod (prepared x).laterPart (prepared x) = some s ∧
        x.selectedMemberIndex < x.tax.members.length := by
    simp [hasLedger,MembersLaw.by_period]
  cases h : MembersLaw.electPeriod (prepared x).laterPart (prepared x) <;> cases y <;>
    simp [currentRun,currentLaw,law,←transition_agrees,h,inTransition] <;> grind

def crossPte : EntityFacts :=
  let p := periodCase 2025 7 1 true 1000
  ⟨p.period,p.facts,800,1,5000,0⟩

def pte : Rule := StatutoryCheck.rule currentLaw currentRun pte_agrees crossPte

theorem fiscal_old_election :
    (prepared crossPte).laterPart = false ∧
    (MembersLaw.electPeriod false (prepared crossPte)).map Summary.shareYearIfQualified = some 2026 ∧
    years ⟨2025,none⟩ = .ordinary (false,⟨2031,12,1⟩,⟨2032,12,1⟩) :=
  by decide +kernel

end TaxLaw.CheckCalifornia.Recent
