import TaxLaw.CheckCorporatePartDefinitions
import TaxLaw.CheckCorporateSeparateDuties

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace EmergencyLoss

structure Disaster where
  disasterYearBegan : Nat
  municipalityOrCountyInCalifornia : Bool
  governorProclaimedStateOfEmergency : Bool
  causedLoss : Bool
  deriving Repr, ToJson, FromJson

def covered (d : Disaster) :=
  d.disasterYearBegan ≥ 2014 && d.disasterYearBegan < 2029 &&
  d.municipalityOrCountyInCalifornia && d.governorProclaimedStateOfEmergency && d.causedLoss

def Declared (d : Disaster) :=
  d.causedLoss ∧ d.governorProclaimedStateOfEmergency ∧ d.municipalityOrCountyInCalifornia ∧
    2014 ≤ d.disasterYearBegan ∧ d.disasterYearBegan ≤ 2028

theorem proclaimed_area (d : Disaster) : covered d ↔ Declared d := by
  simp [covered,Declared]
  grind

inductive Filing where
  | noElection
  | original (filed : Nat)
  | amended (filed : Nat)
  deriving Repr, ToJson, FromJson

structure Relief where
  disaster : Disaster
  priorYearElection : Filing
  disasterReturnDueIncludingExtensions : Nat
  limitingLawSection : String
  expresslyOverridesProtection : Bool
  deriving Repr, ToJson, FromJson

structure Consequences where
  apply165i : Bool
  timelyForImmediatelyPrecedingTaxYear : Bool
  disregardLimitationForAttributableNOL : Bool
  deriving Repr, ToJson, DecidableEq

def beforeDeadline (r : Relief) : Bool :=
  match r.priorYearElection with
  | .noElection => false
  | .original d | .amended d => decide (d ≤ r.disasterReturnDueIncludingExtensions)

def OnTime (r : Relief) :=
  ∃ d, d ≤ r.disasterReturnDueIncludingExtensions ∧
    (r.priorYearElection = .original d ∨ r.priorYearElection = .amended d)

theorem last_day_inclusive (r : Relief) : beforeDeadline r ↔ OnTime r := by
  cases h : r.priorYearElection <;> simp [OnTime, beforeDeadline, h]

def protect (statutoryException : String) (r : Relief) : Option Consequences :=
  if covered r.disaster then
    some ⟨true, beforeDeadline r, r.limitingLawSection != statutoryException && !r.expresslyOverridesProtection⟩
  else none

theorem protection_survives_late_election (e : String) (r : Relief) (c : Consequences) :
    protect e r = some c ↔ Declared r.disaster ∧ c.apply165i ∧
    (c.timelyForImmediatelyPrecedingTaxYear ↔ OnTime r) ∧
    (c.disregardLimitationForAttributableNOL ↔ ¬r.expresslyOverridesProtection ∧ r.limitingLawSection ≠ e) := by
  cases c
  simp [protect, ← proclaimed_area, ← last_day_inclusive]
  grind

structure Report where
  due : Nat
  recipient : String
  peopleAndEntitiesBenefiting : Nat
  followGovernmentCode9795 : Bool
  exception19542ForReport : Bool
  deriving Repr, ToJson, DecidableEq

/-- One row per distinct taxpayer, indicating allowances under the two parts. -/
structure Beneficiaries where
  reportYear : Nat
  allowedUnderEachPart : List (Bool × Bool)
  deriving Repr, ToJson, FromJson

def annualReport (r : Beneficiaries) : Option Report :=
  if r.reportYear < 2025 || r.reportYear > 2029 then none else
    some ⟨10000 * r.reportYear + 501,"Legislature",(r.allowedUnderEachPart.filter fun b => b.1 || b.2).length,true,true⟩

theorem count_each_beneficiary (r : Beneficiaries) (v : Report) :
    annualReport r = some v ↔ 20250501 ≤ v.due ∧ v.due < 20291201 ∧
      v.due = 10000 * r.reportYear + 501 ∧ v.recipient = "Legislature" ∧
      v.peopleAndEntitiesBenefiting = (r.allowedUnderEachPart.map fun b => if b.1 ∨ b.2 then 1 else 0).sum ∧
      v.followGovernmentCode9795 ∧ v.exception19542ForReport := by
  have e (rows : List (Bool × Bool)) : (rows.filter fun b => b.1 || b.2).length =
      (rows.map fun b => if b.1 ∨ b.2 then 1 else 0).sum := by
    induction rows with
    | nil => rfl
    | cons p ps ih => cases p with
      | mk x y => cases x <;> cases y <;> simp [ih, Nat.add_comm]
  cases v
  simp [annualReport,e]
  grind

def localEmergency : Disaster := ⟨2025,true,true,true⟩
def claim : Relief := ⟨localEmergency,.amended 20261015,20261015,"17276.24",false⟩
def companyRelief := scopedRule (protection_survives_late_election "24416")
  { claim with limitingLawSection := "24416.24" }
def ownClaim := scopedRule (protection_survives_late_election "17276") claim
def report := scopedRule count_each_beneficiary ⟨2025,[(true,false),(false,false),(false,true)]⟩

inductive Question where
  | taxpayer (record : Relief)
  | board (record : Beneficiaries)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | taxpayer (rights : Consequences)
  | board (duty : Report)
  deriving Repr, ToJson, DecidableEq

def bothDuties : Question → Outcome Answer
  | .taxpayer x => identified .taxpayer (ownClaim.run x)
  | .board rs => identified .board (report.run rs)

def Recovery : Question → Outcome Answer → Prop
  | .taxpayer x => Assigned .taxpayer (ownClaim.law x)
  | .board rs => Assigned .board (report.law rs)

theorem loss_and_public_account (x : Question) (y : Outcome Answer) : bothDuties x = y ↔ Recovery x y := by
  cases x with
  | taxpayer r => exact assigned (ownClaim.agrees r) Answer.taxpayer y
  | board rs => exact assigned (report.agrees rs) Answer.board y

def personalRelief := rule Recovery bothDuties loss_and_public_account (.taxpayer claim)

theorem ordinary_carryover_rules_preserved :
    protect "17276" claim = some ⟨true,true,true⟩ ∧
    protect "17276" { claim with priorYearElection := .original 20261016 } = some ⟨true,false,true⟩ ∧
    protect "17276" { claim with limitingLawSection := "17276" } = some ⟨true,true,false⟩ := by decide +kernel

theorem last_report_before_repeal :
    annualReport ⟨2024,[]⟩ = none ∧
    annualReport ⟨2026,[(true,true)]⟩ = some ⟨20260501,"Legislature",1,true,true⟩ ∧
    annualReport ⟨2029,[]⟩ = some ⟨20290501,"Legislature",0,true,true⟩ ∧
    annualReport ⟨2030,[]⟩ = none := by decide +kernel

end EmergencyLoss
end TaxLaw.CheckCorporate
