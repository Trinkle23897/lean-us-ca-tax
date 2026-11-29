import TaxLaw.FamilyAndContributedBasis
namespace TaxLaw.MembersLaw
open Lean
open FirmPartner
open California (Date)
deriving instance Repr, ToJson, FromJson for FirmPartner.Stake, FirmPartner.Event
def fractionOK (a : Stake) := a.profits ≤ 10000 && a.capital ≤ 10000

structure HoldingTest where
  twoYearLock : Option Nat
  preventionRegulationsRequireChange : Bool
  approvedOtherYearForNondeferralPurpose : Option Nat
  proposedMajorityYear : Nat
  aggregateOnEachTestingDayForProposedYear : List Stake
  noOtherMajorityAndOtherRequiredChangesReviewed : Bool
  commonPrincipalYear : Option Nat
  regulatoryFallback : Option Nat
  deriving Repr, ToJson, FromJson

def testing (x : HoldingTest) := x.noOtherMajorityAndOtherRequiredChangesReviewed &&
  !x.aggregateOnEachTestingDayForProposedYear.isEmpty && x.aggregateOnEachTestingDayForProposedYear.all fractionOK

def retainYear (q : HoldingTest) :=
  q.approvedOtherYearForNondeferralPurpose <|>
    (if q.preventionRegulationsRequireChange then none else q.twoYearLock)
def usualYear (q : HoldingTest) :=
  if q.aggregateOnEachTestingDayForProposedYear.all majority then q.proposedMajorityYear
  else q.commonPrincipalYear.getD (q.regulatoryFallback.getD 1231)
def annualMethod (q : HoldingTest) :=
  if testing q then some ((retainYear q).getD (usualYear q)) else none

def MajorityOnEach (q : HoldingTest) :=
  ∀ s ∈ q.aggregateOnEachTestingDayForProposedYear, s.profits > 5000 ∧ s.capital > 5000
theorem tests_each_day (q : HoldingTest) (v : Nat) :
    annualMethod q = some v ↔ testing q ∧
    (∀ y, retainYear q=some y → v=y) ∧ (retainYear q=none →
      (MajorityOnEach q → v=q.proposedMajorityYear) ∧
      (¬MajorityOnEach q → v=q.commonPrincipalYear.getD (q.regulatoryFallback.getD 1231))) := by
  have h : q.aggregateOnEachTestingDayForProposedYear.all majority ↔ MajorityOnEach q := by
    simp [MajorityOnEach,majority]
  rw [←h]
  unfold annualMethod usualYear
  cases retainYear q <;> simp <;> grind

def yearChange (s : Stake × Bool × Bool × Nat × Bool) :=
  (principal s.1, !principal s.1 || s.2.1 || s.2.2.1,
    (1 ≤ s.2.2.2.1 && s.2.2.2.1 ≤ 2 && !s.2.2.2.2))

theorem may_change (s : Stake × Bool × Bool × Nat × Bool) (v : Bool × Bool × Bool) :
    some (yearChange s) = some v ↔ (v.1 ↔ 500 ≤ s.1.profits ∨ 500 ≤ s.1.capital) ∧
    (v.2.1 ↔ (v.1 → s.2.1 ∨ s.2.2.1)) ∧
    (v.2.2 ↔ (s.2.2.2.1=1 ∨ s.2.2.2.1=2) ∧ ¬s.2.2.2.2) := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp [yearChange,principal] <;> grind

structure Reduction where
  currentPartnerPeriod : AccountingYear.Interval
  regularFirmEnd : Date
  eventDate : Date
  firmEndsUnder708 : Bool
  holderInterestEndsEntirely : Bool
  deriving Repr, ToJson, FromJson
def datesReady (q : Reduction) :=
  PteLedger.inOrder q.currentPartnerPeriod && q.regularFirmEnd.valid && q.eventDate.valid &&
    q.eventDate.stamp ≤ q.regularFirmEnd.stamp
def periodEnds (q : Reduction) :=
  let firm := if q.firmEndsUnder708 then q.eventDate else q.regularFirmEnd
  let holder := if q.holderInterestEndsEntirely then q.eventDate else firm
  if datesReady q then some (firm,holder,PteLedger.during q.currentPartnerPeriod holder) else none

theorem end_for_one (q : Reduction) (v : Date × Date × Bool) :
    periodEnds q = some v ↔ datesReady q ∧
    v.1 = (if q.firmEndsUnder708 then q.eventDate else q.regularFirmEnd) ∧
    v.2.1 = (if q.firmEndsUnder708 ∨ q.holderInterestEndsEntirely then q.eventDate else q.regularFirmEnd) ∧
    (v.2.2 ↔ q.currentPartnerPeriod.first.stamp ≤ v.2.1.stamp ∧ v.2.1.stamp ≤ q.currentPartnerPeriod.last.stamp) := by
  rcases v with ⟨a,b,c⟩
  by_cases r : datesReady q
  · simp only [periodEnds,PteLedger.during,r,↓reduceIte,Option.some.injEq,Prod.mk.injEq,true_and]
    cases q.firmEndsUnder708 <;> cases q.holderInterestEndsEntirely <;> cases c <;> simp <;> grind
  · simp [periodEnds,r]

def isContinuation : Event → Option Bool
  | .ongoing c => some c
  | .mergerOrDivision s => if fractionOK s then some (majority s) else none

theorem continues_if (q : Event) (v : Bool) :
    isContinuation q = some v ↔
    match q with
    | .ongoing c => v=c
    | .mergerOrDivision s => fractionOK s ∧ (v ↔ s.profits > 5000 ∧ s.capital > 5000) := by
  cases q <;> cases v <;> simp [isContinuation,majority] <;> grind

def rollback (q : Nat × Bool) :=
  (q.1≥2019 || (q.1==2018 && q.2),q.1==2018)
theorem technical_termination (q : Nat × Bool) (v : Bool × Bool) :
    some (rollback q) = some v ↔ (v.1 ↔ q.1≥2019 ∨ (q.1=2018 ∧ q.2)) ∧
    (v.2 ↔ q.1=2018) := by rcases v with ⟨_,_⟩;unfold rollback;grind

def majorityYear (c : Nat) : HoldingTest :=
  ⟨none,false,none,630,[⟨5600,5600⟩,⟨6600,c⟩],true,none,some 1031⟩
def endEarly (whole : Bool) : Reduction :=
  ⟨⟨⟨2025,1,1⟩,⟨2025,12,31⟩⟩,⟨2026,4,30⟩,⟨2025,7,1⟩,false,whole⟩
end TaxLaw.MembersLaw
