import TaxLaw.CreditQueries
namespace TaxLaw.FilingCredit
open Lean
open TaxCode.Individual

-- §24(b)(2) compared with the actual substitution in §24(h)(3).
-- Inputs for the unamended threshold have been classified under §7703.
def initialThreshold (joint married : Bool) : Int :=
  if joint then 110000 else if married then 55000 else 75000
def annualThreshold (y : Nat) (joint married : Bool) : Int :=
  if 2017 < y then (if joint then 400000 else 200000) else initialThreshold joint married

theorem threshold_substitution (f : Filing) (married : Bool) :
    annualThreshold 2025 (f == .mfj) married = D.ctcThreshold f ∧
      annualThreshold 2025 (f == .mfj) married ≠ initialThreshold (f == .mfj) married := by
  cases f <;> cases married <;> decide +kernel

/-- Necessary and sufficient conditions for each of the three federal
    roles in this model. "deceased" is the official documentary exception. -/
theorem person_conditions (x : ChildFacts) (h : Number) (s : Option Number) :
    let r := roles x h s
    let listed := x.nameIdentificationOn8812 ∧ x.dependent152 ∧
      x.citizenNationalOrUSResidentOrEligibleAdoption
    (r.for24 ↔ listed ∧ x.qualifyingChild152IncludingAnyRelease ∧ x.age < 17 ∧
      (x.id.strictWork ∨ deceased x) ∧ ctcFiler h s) ∧
    (r.forODC ↔ ¬r.for24 ∧ listed ∧ (x.id.dependentTIN ∨ deceased x) ∧ odcFiler h s) ∧
    (r.countsInFederalTable ↔ commonEIC x ∧ x.cohabitationTestInUS ∧
      x.nameAgeIdentification32 ≠ .missing ∧ (x.id.work ∨ deceased x)) := by
  simp only [roles,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne]
  grind

theorem actual_schedule (k : Nat) (joint : Bool) (earned adjusted : Int) :
    let t := D.eicParams k
    let nominal := t.cp * min earned t.eia
    let ceiling := t.cp*t.eia - t.pp * max 0 (max adjusted earned-t.thr joint)
    let amount := D.eicScaled t.cp t.pp t.eia (t.thr joint)
    amount earned adjusted = max 0 (min nominal ceiling) ∧
      amount earned adjusted = (if adjusted < t.thr joint then amount earned earned
                                 else min (amount earned earned) (amount adjusted adjusted)) ∧
      amount earned adjusted ≤ t.cp*t.eia ∧ D.eicTable k joint earned ≤ t.maxCredit :=
  ⟨rfl,D.worksheet_rule_exact k joint earned adjusted,D.eicScaled_le_max k joint earned adjusted,
     D.table_le_max k joint earned⟩

-- Literal pointers, retained despite renumbering in the federal
-- statute. No new monetary entitlement is inferred from the pointer.
inductive TerritoryNote where
  | puertoRicoRefund | puertoRicoAdvance | samoaSimilar
  deriving DecidableEq
def territoryReference (note : TerritoryNote) (year : Nat) (approvedPlan : Bool) :
    Option String :=
  match note with
  | .puertoRicoRefund => some "§24(i)(1)"
  | .puertoRicoAdvance => some "§7527A(e)(4)(A)"
  | .samoaSimilar =>
    if approvedPlan || year < 2021 then none else
    if year = 2021 then some "§24(i)(1), substituted American Samoa or Puerto Rico"
    else some "§24(k)(2)(B), similar rules"

theorem possession_years (approved : Bool) (year : Nat) (later : year > 2021) :
    territoryReference .puertoRicoRefund year approved = some "§24(i)(1)" ∧
    territoryReference .puertoRicoAdvance year approved = some "§7527A(e)(4)(A)" ∧
    territoryReference .samoaSimilar year approved =
      (if approved then none else some "§24(k)(2)(B), similar rules") ∧
    territoryReference .samoaSimilar 2021 false =
      some "§24(i)(1), substituted American Samoa or Puerto Rico" := by
  cases approved <;> simp [territoryReference,show ¬year < 2021 by omega,show year ≠ 2021 by omega]

-- RTC §17052(c),(k),(l),(p). Changes of period are isolated.
-- This table does not assert a full prior-year return.
def nameCA : CreditCA → String
  | .earned => "California Earned Income Tax Credit"
  | .young => "Young Child Tax Credit"
  | .foster => "Foster Youth Tax Credit"

structure Changes where
  appliesChapter722Of2016 : Bool
  selfEmploymentIncluded : Bool
  childlessAge18 : Bool
  stateIDsPermitted : Bool
  youngChildAmendmentExceptSeparatelyTimedReductions : Bool

def provisionsCA (y : Nat) : Changes :=
  ⟨decide (2016 ≤ y),decide (2017 ≤ y),decide (2018 ≤ y),decide (2020 ≤ y),decide (2022 ≤ y)⟩
def netEmploymentAllowed (y : Nat) (w : Receipt) :=
  match w with
  | .adjustedSelfEmployment v => if (provisionsCA y).selfEmploymentIncluded then v else 0
  | _ => taxablePay true w

theorem year_substitutions (n : Int) :
    (provisionsCA 2025) = ⟨true,true,true,true,true⟩ ∧
    netEmploymentAllowed 2016 (.adjustedSelfEmployment n) = 0 ∧
    netEmploymentAllowed 2017 (.adjustedSelfEmployment n) = n ∧
    nameCA .earned = "California Earned Income Tax Credit" := ⟨rfl,rfl,rfl,rfl⟩

theorem budget_prerequisite (y : Nat) (c : CreditCA) (b : AuditBudget) :
    preconditions y c b ↔ b.authorized ∧
      (match c with | .earned => 2015 | .young => 2019 | .foster => 2022) ≤ y := by
  change (decide (firstCA c ≤ y) && b.authorized) = true ↔ b.authorized ∧ firstCA c ≤ y
  simp [and_comm]

-- No joint increment to either CA amount. Same nominal percentage
-- applies to the credit and phaseout in the first range.
def primaryCA (_joint : Bool) (k : Nat) :=
  let (cp,originalStart) := primaryNominal k
  ((cp,cp),(originalStart,originalStart),peak25 k)

theorem same_column (k : Nat) :
    primaryCA true k = primaryCA false k ∧
      (primaryCA true k).1.1 = (primaryCA false k).1.2 ∧
      (primaryCA true k).2.1.1 = (primaryCA false k).2.1.2 := ⟨rfl,rfl,rfl⟩

theorem nominal_youth (k : CreditCA) (y : Nat) (b : AuditBudget)
    (yes : preconditions y k b) :
    applyRaw b 1176 = (1176*b.overrideBp.getD 0,10000) := by
  have paid := ((budget_prerequisite y k b).mp yes).1
  simp [applyRaw,effectiveBp,paid]
end TaxLaw.FilingCredit
