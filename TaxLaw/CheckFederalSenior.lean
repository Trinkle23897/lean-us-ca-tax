import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalMarriage
import TaxLaw.SeparateDeduction

namespace TaxLaw.CheckFederalSenior
open Lean StatutoryCheck

open California (Date)
open TaxCode.Individual (Filing)
open Definitions (IncomeStatus)

-- An issued number must also appear on this return. The input carries
-- its class, never the number. A late SSN remains a TIN.
inductive NumberOnReturn where
  | absent | tin | citizenSSNByDeadline | employmentSSNByDeadline
  deriving Repr, DecidableEq, ToJson, FromJson

def NumberOnReturn.workNumber (x : NumberOnReturn) :=
  x == .citizenSSNByDeadline || x == .employmentSSNByDeadline

-- An Indian student or apprentice must fall under treaty Art. 21(2)
-- during a reasonable education or training period. A resident election
-- covering the year uses resident. Family claims reflect §873 and treaties.
inductive Residence where
  | resident | indiaArticle21 | nonresidentWithFamilyClaims | otherNonresident | dualStatus
  deriving Repr, DecidableEq, ToJson, FromJson

structure Adult where
  birthday65 : Date
  numberOnReturn : NumberOnReturn
  claimableByAnother : Bool
  deriving Repr, ToJson, FromJson

def aged (a : Adult) (d : Date) := decide (a.birthday65.stamp ≤ (California.Statute.tomorrow d).stamp)
def qualifies (a : Adult) (d : Date) := aged a d && a.numberOnReturn.workNumber

def seniorPerson (a : Adult) (d : Date) : Prop :=
  (a.numberOnReturn = .citizenSSNByDeadline ∨ a.numberOnReturn = .employmentSSNByDeadline) ∧
  ¬ (California.Statute.tomorrow d).stamp < a.birthday65.stamp

theorem age_and_number (a : Adult) (d : Date) : qualifies a d = true ↔ seniorPerson a d := by
  simp [qualifies, aged, NumberOnReturn.workNumber, seniorPerson, and_comm]

structure Spouse where
  adult : Adult
  incomeAfterCommunityAllocation : IncomeStatus
  filedOwnReturn : Bool
  deriving Repr, ToJson, FromJson

-- Dependency and treaty classification are upstream facts. An infant
-- entry is the Form 1040 return substantiation in lieu of a number.
inductive DependentRecord where
  | qualifyingChildWithTin | qualifyingRelativeWithTin
  | liveBornAndDied2025ChildWithRecord | unidentified | failsDependency
  deriving Repr, DecidableEq, ToJson, FromJson

def admitted (d : DependentRecord) := d != .unidentified && d != .failsDependency

structure Profile where
  household : CheckFederalMarriage.Household
  filing : Filing
  residence : Residence
  taxpayer : Adult
  taxpayerDeath : Option Date
  spouse : Option Spouse
  dependents : List DependentRecord
  deriving Repr, ToJson, FromJson

def married (x : Profile) :=
  x.household.unionAtMeasurement == .marriage && !CheckFederalMarriage.livedApart x.household
def joint (x : Profile) := x.filing == .mfj
def close (x : Profile) := x.taxpayerDeath.getD x.household.lastDay
def spouseClose (x : Profile) := CheckFederalMarriage.day x.household

def profileOK (x : Profile) :=
  let h := x.household
  CheckFederalMarriage.datesOK h && x.taxpayer.birthday65.valid && (close x).valid &&
  h.firstDay.stamp ≤ (close x).stamp && (close x).stamp ≤ h.lastDay.stamp &&
  x.spouse.all (fun s => s.adult.birthday65.valid && (!joint x || !s.filedOwnReturn)) &&
  (x.spouse.isSome == (h.unionAtMeasurement == .marriage)) &&
  (if married x then (joint x && !h.separateReturn && x.residence == .resident) ||
      (h.separateReturn && (x.filing == .mfs || x.filing == .hoh))
   else x.filing != .mfs && !joint x)

def spouseClaim (x : Profile) (s : Spouse) :=
  s.adult.numberOnReturn != .absent && (joint x ||
    (x.residence != .otherNonresident && s.incomeAfterCommunityAllocation != .hasGross &&
      !s.adult.claimableByAnother))

def spouse151 (x : Profile) (s : Spouse) : Prop :=
  s.adult.numberOnReturn ≠ .absent ∧ (x.filing = .mfj ∨
    (s.adult.claimableByAnother = false ∧ s.incomeAfterCommunityAllocation ≠ .hasGross ∧
    x.residence ≠ .otherNonresident))

theorem spouse_claim_exact (x : Profile) (s : Spouse) :
    spouseClaim x s = true ↔ spouse151 x s := by
  simp [spouseClaim, joint, spouse151, and_comm]

def numberQualified (x : Profile) : Nat :=
  if married x && !joint x then 0 else
    (if qualifies x.taxpayer (close x) then 1 else 0) +
    (if joint x && x.spouse.any (fun s => qualifies s.adult (spouseClose x)) then 1 else 0)

-- Two separate §151(d)(5)(C) deductions on a joint return. Each
-- individual needs their own timely, employment-valid SSN.
noncomputable def unitCount (x : Profile) : Nat := by
  classical
  exact if x.household.unionAtMeasurement = .marriage ∧
      ¬ CheckFederalMarriage.conditionsB x.household ∧ x.filing ≠ .mfj then 0 else
    (if seniorPerson x.taxpayer (close x) then 1 else 0) +
    (if x.filing = .mfj ∧ ∃ s, x.spouse = some s ∧ seniorPerson s.adult (spouseClose x) then 1 else 0)

theorem units_match (x : Profile) : numberQualified x = unitCount x := by
  classical
  simp only [unitCount, ← CheckFederalMarriage.apart_exact, ← age_and_number,
    numberQualified, married, joint, Bool.and_eq_true, beq_iff_eq]
  cases h : x.spouse <;> simp [and_assoc]

-- The statute adds exclusions from gross income. Use Form 2555
-- line 43. Schedule 1-A lines 2b and 2c describe a different sum.
-- The excluded and deducted parts of a housing amount are distinct.
structure Income where
  grossCents : Int
  aboveLineCents : Nat
  section911AdjustmentCents : Nat
  excluded931Cents : Nat
  excluded933Cents : Nat
  deriving Repr, ToJson, FromJson

def agi (i : Income) := i.grossCents - i.aboveLineCents
def modified (i : Income) := agi i + i.section911AdjustmentCents + i.excluded931Cents + i.excluded933Cents

-- Start from the net amount on Form 2555 line 45 and restore
-- the allocable deductions on line 44 to obtain the gross exclusion.
def Income.from2555 (i : Income) (line45 line44 : Nat) :=
  {i with section911AdjustmentCents := line45 + line44}

def scheduleMagi (i : Income) (line45 line50 : Nat) :=
  agi i + line45 + line50 + i.excluded931Cents + i.excluded933Cents

theorem foreign_reconciliation (i : Income) (net disallowed housingDeducted : Nat) :
    modified (i.from2555 net disallowed) = scheduleMagi i net housingDeducted ↔
      disallowed = housingDeducted := by
  unfold modified Income.from2555 scheduleMagi agi
  simp
  omega

def eachHundredths (x : Profile) (i : Income) :=
  let over := (modified i - if joint x then 15000000 else 7500000).toNat
  60000000 - 6 * over

def statutoryRate (f : Filing) (i : Income) : Nat :=
  let limit := if f = .mfj then (15000000 : Int) else 7500000
  let magi := i.grossCents + (i.section911AdjustmentCents + i.excluded931Cents + i.excluded933Cents) - i.aboveLineCents
  if magi ≤ limit then 60000000 else if magi ≥ limit+10000000 then 0
  else (6 * (limit + 10000000 - magi)).toNat

theorem phaseout_match (x : Profile) (i : Income) :
    eachHundredths x i = statutoryRate x.filing i := by
  simp only [eachHundredths,statutoryRate,modified,agi,joint,beq_iff_eq]
  split <;> split <;> (try split) <;> omega

structure Amount where
  identifiedTaxpayer : Bool
  spouseOnReturn : Bool
  identifiedDependentCount : Nat
  ordinaryExemptionCents : Nat
  qualifyingSeniors : Nat
  enhancedHundredthsOfCent : Nat
  deriving Repr, DecidableEq, ToJson

def compute (x : Profile) (i : Income) : Amount :=
  let n := numberQualified x
  let deps := if x.residence == .otherNonresident then 0 else (x.dependents.filter admitted).length
  ⟨x.taxpayer.numberOnReturn != .absent,x.spouse.any (spouseClaim x),deps,0,n,eachHundredths x i * n⟩

noncomputable def prescribed (x : Profile) (i : Income) : Amount := by
  classical
  let deps := if x.residence = .otherNonresident then 0 else
    (x.dependents.filter (fun d => decide (d = .qualifyingChildWithTin ∨ d = .qualifyingRelativeWithTin ∨
      d = .liveBornAndDied2025ChildWithRecord))).length
  exact ⟨decide (x.taxpayer.numberOnReturn ≠ .absent),
    decide (∃ s, x.spouse = some s ∧ spouse151 x s),deps,0,
    unitCount x,unitCount x * statutoryRate x.filing i⟩

theorem compute_exact (x : Profile) (i : Income) : compute x i = prescribed x i := by
  classical
  have d : admitted = (fun d => decide (d = .qualifyingChildWithTin ∨ d = .qualifyingRelativeWithTin ∨
      d = .liveBornAndDied2025ChildWithRecord)) := by
    funext a
    cases a <;> decide
  have s : x.spouse.any (spouseClaim x) = decide (∃ s, x.spouse = some s ∧ spouse151 x s) := by
    cases h : x.spouse <;> simp [← spouse_claim_exact]
  simp [compute,prescribed,d,s,units_match,phaseout_match,Nat.mul_comm]
  cases x.taxpayer.numberOnReturn <;> decide

inductive Facts where
  | nonindividual | individual (profile : Profile) (income : Income)
  deriving Repr, ToJson, FromJson

def missing := "Reconcile the return type, marriage record, spouse and age records for this 2025 taxable year"

def run : Facts → Outcome Amount
  | .nonindividual => .outside
  | .individual x i => if profileOK x then .ordinary (compute x i) else .needs missing

def law : Facts → Outcome Amount → Prop
  | .nonindividual, y => y = .outside
  | .individual x i, y => profileOK x = true ∧ y = .ordinary (prescribed x i) ∨
      profileOK x = false ∧ y = .needs missing

theorem agrees (x : Facts) (y : Outcome Amount) : run x = y ↔ law x y := by
  cases x <;> simp only [run,law,compute_exact] <;> grind

def senior : Adult := ⟨⟨2026,1,1⟩,.citizenSSNByDeadline,false⟩
def couple : Profile :=
  ⟨⟨⟨2025,1,1⟩,⟨2025,12,31⟩,none,.marriage,false,true,0,0,184,[]⟩,.mfj,.resident,
     senior,none,some ⟨senior,.hasGross,false⟩,[]⟩
def highIncome : Income := ⟨19900000,0,100000,0,0⟩

theorem gradual_and_personal :
    (compute couple highIncome).enhancedHundredthsOfCent = 60000000 ∧
    (compute {couple with taxpayer := {senior with numberOnReturn := .tin}} highIncome).enhancedHundredthsOfCent =
      30000000 ∧
    (compute couple {highIncome with grossCents := 24900000}).enhancedHundredthsOfCent = 0 ∧
    numberQualified {couple with household := {couple.household with spouseDeath := some ⟨2025,12,30⟩}} = 1 :=
  by decide +kernel

def exemptions := rule law run agrees (.individual couple highIncome)

end TaxLaw.CheckFederalSenior
