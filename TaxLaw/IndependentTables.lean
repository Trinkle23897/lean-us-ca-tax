import TaxLaw.CheckFederalOrdinary
import TaxLaw.CheckStateSchedule
import TaxLaw.CheckCaliforniaBehavioral

namespace TaxLaw.IndependentTables
open StatutoryCheck

namespace Federal
open CheckFederalOrdinary
open TaxCode.Individual (Filing)

private def byIncome (f : Filing) (dollars : Nat) : Outcome TableAmount :=
  if dollars ≤ 99999 then
    match Printed.entry f dollars Printed.irs.lines with
    | some n => .ordinary ⟨n⟩
    | none => .needs "IRS table entry"
  else .outside

def predict (b : Basis) : Outcome TableAmount :=
  match b with
  | .reported63 ⟨.individual f false, t⟩ => byIncome f t
  | .reported63 _ => .outside
  | .deducted r =>
    if r.shortDueToAccountingChange443a1 then .outside
    else if CheckFederalStandard.documented r then
      let n := (CheckFederalStandard.assess r).signedTaxableHundredths
      byIncome r.persons.filing ((n.toNat + 5000) / 10000)
    else .needs verify

private theorem ordinary_at (f : Filing) (t : Nat) :
    (if t < 100000 then .ordinary ⟨TaxCode.Individual.C.line16Tax f t⟩
     else .outside) = byIncome f t := by
  by_cases h : t ≤ 99999
  · simp [byIncome, h, show t < 100000 by omega, Printed.federal f t (by omega) (by omega)]
  · simp [byIncome, h, show ¬ t < 100000 by omega]

theorem table_result (b : Basis) : table.run b = predict b := by
  change run b = _
  cases b with
  | reported63 i =>
    rcases i with ⟨o,t⟩
    cases o with
    | individual f short =>
      cases short <;> simp [run, tableOwner, obtain, predict, ordinary_at]
    | estate | trust => rfl
  | deducted r =>
    cases c : r.shortDueToAccountingChange443a1 <;>
      cases h : CheckFederalStandard.documented r <;>
      simp only [run, tableOwner, obtain, predict, fromReturn, c, h, Bool.false_eq_true,
        ↓reduceIte, ordinary_at]

end Federal

namespace State
open CheckStateSchedule

/-- The base for a fallback schedule is determined outside §17048. -/
def predict (x : Base) : Outcome Method :=
  let f := status x.kind
  if x.kind = .person f false false ∧ x.taxable ≤ 100000 then
    if x.taxable = 0 then .ordinary (.table 0)
    else match California.listedTax f x.taxable California.published.rows with
      | some n => .ordinary (.table n)
      | none => .needs "FTB table entry"
  else .special (.rateSchedule (California.schedule (California.bands f) x.taxable))

theorem table_result (x : Base) : tables.run x = predict x := by
  change compute x = _
  obtain ⟨v, rows, method⟩ := (selected x (compute x)).1 rfl
  rcases method with ⟨ok, reply⟩ | ⟨no, reply⟩
  · rw [reply]
    rcases rows with ⟨_, ⟨zero, rfl⟩ | ⟨pos, listed⟩⟩ | ⟨no, _⟩
    · simp only [predict, ite_eq_left (show _ ∧ _ from ok), ite_eq_left zero]
    · simp only [predict, ite_eq_left (show _ ∧ _ from ok), ite_eq_right (Nat.ne_of_gt pos), listed]
    · contradiction
  · rw [reply]
    rcases rows with ⟨ok, _⟩ | ⟨_, rfl⟩
    · contradiction
    · simp only [predict, ite_eq_right (show ¬ (_ ∧ _) from no)]

end State

namespace Health
open CheckCalifornia

def additional (taxable : Int) : Outcome HealthEffect :=
  let cents := taxable - 1000000
  if 0 < cents then
    let dollars := cents / 100 + if cents % 100 ≥ 50 then 1 else 0
    .ordinary (.surcharge ⟨cents, dollars, 17041, false, false, false⟩)
  else .outside

def predict : HealthBase → Outcome HealthEffect
  | .resident540 line19 => additional line19
  | .nonresident540NR line35 => additional line35
  | .trustOrEstate541 a b => additional (a + b)
  | .qualifiedSettlementFund | .corporationPart11 => .outside
  | .group540NR groups =>
    if 1000000 < groups.sum then .special (.groupRateInstead 100 groups) else .outside

private theorem rounds (base : Int) : healthOn base (additional base) := by
  unfold additional
  dsimp only
  split <;> simp only [healthOn]
  · split <;> simp <;> omega
  · omega

theorem additional_result (x : HealthBase) : behavioral.run x = predict x := by
  apply (health_agrees x _).2
  cases x with
  | resident540 _ | nonresident540NR _ | trustOrEstate541 _ _ => exact rounds _
  | group540NR groups =>
    simp only [healthLaw, predict]
    split <;> grind
  | qualifiedSettlementFund | corporationPart11 => rfl

end Health

/-- A qualifying lump-sum case is removed from the usual FTB lookup. -/
theorem separate_lump_sum :
    CheckStateSchedule.compute ⟨.person .single false false, 50⟩ =
      .ordinary (.table 0) ∧
    CheckStateSchedule.compute ⟨.person .single true false, 50⟩ =
      .special (.rateSchedule 1) := by decide +kernel

/-- Compare the two potential bases for the §18535(a) threshold. -/
theorem group_and_individual :
    CheckCalifornia.healthRun (.group540NR [1001000]) =
      .special (.groupRateInstead 100 [1001000]) ∧
    CheckCalifornia.healthRun (.nonresident540NR (1001000-5706)) =
      .outside := by decide +kernel

end TaxLaw.IndependentTables
