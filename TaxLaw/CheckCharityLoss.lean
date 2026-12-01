import TaxLaw.StatutoryCheck
import TaxLaw.ElectedCharity

namespace TaxLaw.CheckCharityLoss
open Lean StatutoryCheck TaxExempt

inductive Event
  | noRelevantActivity
  | candidateCampaign (firstLossYear : Nat)
  | substantialLobbyingWithoutElection (firstLossYear : Nat)
  | elected (determinationYear : Nat) (outlays : Years)
  | otherReason
  deriving Repr, ToJson, FromJson

inductive Trigger
  | absent
  | verifyFourYears
  | firstLoss (year : Nat)
  deriving Repr, DecidableEq, ToJson

def trigger : Event → Trigger
  | .noRelevantActivity | .otherReason => .absent
  | .candidateCampaign y | .substantialLobbyingWithoutElection y => .firstLoss y
  | .elected y p =>
    if !fullTest p then .verifyFourYears
    else if (limits p).denialTriggerUSCA then .firstLoss (y+1) else .absent

/-- 26 CFR §1.501(h)-3(b). Compare in cents without rounding a
    quarter-dollar or half-dollar ceiling. Equality preserves exemption. -/
abbrev belowCeilings (years : List Expense) : Prop :=
  let allowance := (years.map (fun p => allowanceCents p.purpose)).sum
  2 * (100 * (years.map Expense.advocacy).sum) ≤ 3*allowance ∧
    4 * (2 * (100 * (years.map Expense.grassroots).sum)) ≤ 3*allowance

def dated : Event → Trigger
  | .candidateCampaign y | .substantialLobbyingWithoutElection y => .firstLoss y
  | .elected y p =>
    if fullTest p then
      if belowCeilings (p.current :: p.preceding) then .absent else .firstLoss (y+1)
    else .verifyFourYears
  | _ => .absent

theorem first_loss (t : Event) : trigger t = dated t := by
  cases t with
  | elected y p =>
    simp [trigger, dated, belowCeilings, limits]
    grind
  | _ => rfl

inductive PrecedingYear
  | churchOrConvention | integratedAuxiliary | affiliatedGroupWithEither | neither
  deriving Repr, DecidableEq, ToJson, FromJson

structure History where
  previouslyExemptAsCharity : Bool
  agencyDeterminedExemptAsCharity : Bool
  event : Event
  statusImmediatelyBeforeFirstLossYear : Option PrecedingYear
  transfersAssetsToCommonControl : Bool
  deriving Repr, ToJson, FromJson

inductive Target
  | federal501c4
  | state23701fUnderCharitySubstitution
  deriving Repr, ToJson, DecidableEq

inductive Effect
  | thereafterExcluded (category : Target) (fromYear : Nat) (reviewTransfer : Bool)
  | churchException (category : Target)
  deriving Repr, ToJson, DecidableEq

def subject (state : Bool) := if state then Target.state23701fUnderCharitySubstitution else .federal501c4

def applyLoss (state : Bool) (x : History) (y : Nat) : Outcome Effect :=
  if y > 2025 then .outside
  else if y < (if state then 2001 else 1988) then .needs "Check law when the organization first lost status"
  else match x.statusImmediatelyBeforeFirstLossYear with
    | none => .needs "Check section 501(h)(5) for the immediately preceding taxable year"
    | some .neither => .ordinary (.thereafterExcluded (subject state) y x.transfersAssetsToCommonControl)
    | some _ => .special (.churchException (subject state))

def run (state : Bool) (x : History) : Outcome Effect :=
  if !x.previouslyExemptAsCharity && !x.agencyDeterminedExemptAsCharity then .outside
  else match trigger x.event with
    | .absent => .outside
    | .verifyFourYears => .needs "Verify the election, expense classifications and four years"
    | .firstLoss y => applyLoss state x y

def consequence (state : Bool) (x : History) (y : Nat) (z : Outcome Effect) : Prop :=
  let first := if state then 2001 else 1988
  let prior := x.statusImmediatelyBeforeFirstLossYear
  (y < first ∧ z = .needs "Check law when the organization first lost status") ∨
  (2025 < y ∧ z = .outside) ∨
  (first ≤ y ∧ y ≤ 2025 ∧
   ((prior = none ∧ z = .needs "Check section 501(h)(5) for the immediately preceding taxable year") ∨
    (prior = some .neither ∧
      z = .ordinary (.thereafterExcluded (subject state) y x.transfersAssetsToCommonControl)) ∨
    ((prior = some .churchOrConvention ∨ prior = some .integratedAuxiliary ∨
      prior = some .affiliatedGroupWithEither) ∧ z = .special (.churchException (subject state)))))

theorem prior_year (ca : Bool) (x : History) (y : Nat) (z : Outcome Effect) :
    applyLoss ca x y = z ↔ consequence ca x y z := by
  have h : (if ca then 2001 else 1988) ≤ 2025 := by split <;> decide
  cases p : x.statusImmediatelyBeforeFirstLossYear with
  | none => simp [applyLoss,consequence,p]; grind
  | some v => cases v <;> simp [applyLoss,consequence,p] <;> grind

def reading (ca : Bool) (x : History) (y : Outcome Effect) : Prop :=
  if x.previouslyExemptAsCharity ∨ x.agencyDeterminedExemptAsCharity then
    match dated x.event with
    | .absent => y = .outside
    | .verifyFourYears => y = .needs "Verify the election, expense classifications and four years"
    | .firstLoss year => consequence ca x year y
  else y = .outside

theorem agrees (ca : Bool) (x : History) (y : Outcome Effect) : run ca x = y ↔ reading ca x y := by
  simp only [run,reading,first_loss]
  cases dated x.event <;> simp [← prior_year] <;> grind

def grantLobbying (dollars : Nat) : Years :=
  ⟨⟨500000,dollars,0⟩, List.replicate 3 ⟨500000,150000,0⟩,true,true⟩

def charity : History := ⟨true,false,.elected 2024 (grantLobbying 150001),some .neither,true⟩

theorem ceiling_and_calendar :
    run true charity = .ordinary (.thereafterExcluded .state23701fUnderCharitySubstitution 2025 true) ∧
    run false charity = .ordinary (.thereafterExcluded .federal501c4 2025 true) ∧
    run false {charity with event := .elected 2024 (grantLobbying 150000)} = .outside ∧
    run false {charity with event := .elected 2025 (grantLobbying 150001)} = .outside ∧
    run true { charity with
      event := .candidateCampaign 2024
      statusImmediatelyBeforeFirstLossYear := some .integratedAuxiliary } =
      .special (.churchException .state23701fUnderCharitySubstitution) := by decide +kernel

def status (state : Bool) := rule (reading state) (run state) (agrees state) charity

def annual (p : Years) : Outcome Trigger :=
  match trigger (.elected 2024 p) with
  | .absent => .ordinary .absent
  | .verifyFourYears => .needs "Verify eligibility, election, affiliations and all four years"
  | .firstLoss year => .special (.firstLoss year)

def nextYear (p : Years) (r : Outcome Trigger) : Prop :=
  if fullTest p then
    if belowCeilings (p.current :: p.preceding) then r = .ordinary .absent
    else r = .special (.firstLoss 2025)
  else r = .needs "Verify eligibility, election, affiliations and all four years"

theorem annual_agrees (p : Years) (r : Outcome Trigger) : annual p = r ↔ nextYear p r := by
  simp only [annual, first_loss, dated, nextYear]
  by_cases h : fullTest p
  · simp only [h, ↓reduceIte]
    by_cases b : belowCeilings (p.current :: p.preceding)
    · rw [ite_eq_left b, ite_eq_left b]; exact eq_comm
    · rw [ite_eq_right b, ite_eq_right b]; exact eq_comm
  · simp only [h]; exact eq_comm

def electionTest := rule nextYear annual annual_agrees (grantLobbying 150001)

end TaxLaw.CheckCharityLoss
