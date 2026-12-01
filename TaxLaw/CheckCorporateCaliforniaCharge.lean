import TaxLaw.CheckCorporateCaliforniaChapter

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

def endingThisYear (x : CaliforniaYear) :=
  x.dissolutionOrWithdrawal.any (fun e => (EnterpriseLaw.formalEnd e).any x.minimum.contact.year.contains)

def EndsThisYear (x : CaliforniaYear) :=
  ∃ p, x.dissolutionOrWithdrawal = some p ∧
    ∃ d, EnterpriseLaw.EndsOn p d ∧ x.minimum.contact.year.contains d

theorem recorded_end (x : CaliforniaYear) : endingThisYear x ↔ EndsThisYear x := by
  simp [endingThisYear, EndsThisYear, any_witness, EnterpriseLaw.filing_not_delivery]

/-- A year's income once included in the measure cannot become a
    second charge at dissolution. §23181(d) singles out old banks. -/
def outstanding (x : CaliforniaYear) :=
  endingThisYear x && x.lastCessation.any (fun c =>
    !c.alreadyIncludedInTaxMeasure && c.ceasedOn.stamp < x.minimum.contact.year.first.stamp &&
    (!x.industry.bankUnder23039 || c.ceasedOn.stamp < 19730101))

def CountAtExit (x : CaliforniaYear) :=
  EndsThisYear x ∧ ∃ c, x.lastCessation = some c ∧ ¬c.alreadyIncludedInTaxMeasure ∧
    c.ceasedOn.stamp < x.minimum.contact.year.first.stamp ∧
    (BusinessSector x.industry .bank → c.ceasedOn.stamp < 19730101)

theorem only_untaxed_cessation (x : CaliforniaYear) : outstanding x ↔ CountAtExit x := by
  simp [outstanding, CountAtExit, recorded_end, any_witness, BusinessSector, and_assoc]
  grind

inductive Levy where
  | ordinary | financial | bank | dissolveOrdinary | dissolveFinancial | income
  deriving Repr, DecidableEq

def coveredExit (x : CaliforniaYear) :=
  x.minimum.classification == .corporation && !shortDormant x.minimum.contact && endingThisYear x

def Dissolution (x : CaliforniaYear) :=
  x.minimum.classification = .corporation ∧ ¬Dormant x.minimum.contact ∧ EndsThisYear x

theorem exit_charge (x : CaliforniaYear) : coveredExit x ↔ Dissolution x := by
  simp [coveredExit, Dissolution, recorded_end, ← no_business_for_fifteen_days, and_assoc]

def reached (x : CaliforniaYear) (q : Levy) : Bool :=
  let b := sector x.industry
  match q with
  | .ordinary => b == .corporation && measuredFranchise x
  | .financial => b == .financial && measuredFranchise x
  | .bank => b == .bank && (measuredFranchise x || coveredExit x ||
        (exposed x.minimum && !shortDormant x.minimum.contact))
  | .dissolveOrdinary => b == .corporation && coveredExit x
  | .dissolveFinancial => b == .financial && coveredExit x
  | .income => measuredIncome x

def Chargeable (x : CaliforniaYear) : Levy → Prop
  | .ordinary => UnderTwo x ∧ BusinessSector x.industry .corporation
  | .financial => UnderTwo x ∧ BusinessSector x.industry .financial
  | .bank => BusinessSector x.industry .bank ∧
       (UnderTwo x ∨ Dissolution x ∨ (Exposure x.minimum ∧ ¬Dormant x.minimum.contact))
  | .dissolveOrdinary => Dissolution x ∧ BusinessSector x.industry .corporation
  | .dissolveFinancial => Dissolution x ∧ BusinessSector x.industry .financial
  | .income => UnderThree x

theorem reaches_taxpayer (x : CaliforniaYear) (q : Levy) : reached x q ↔ Chargeable x q := by
  cases q <;> simp [reached, Chargeable, ← leasing_exception, ← (change_year x).1,
    ← (change_year x).2, ← exit_charge, ← state_link, ← no_business_for_fifteen_days] <;> grind

inductive MeasureYear where
  | current | alreadyEnded | registrationOnly
  deriving Repr, ToJson, DecidableEq

def historicalBase (b : Int) : Base := ⟨0,b,[]⟩

def measure (x : CaliforniaYear) (q : Levy) : Option (MeasureYear × Base) :=
  if q != .income && outstanding x then
    (x.lastCessation.bind (·.cessationYearNetAfterAdjustmentsCents)).map
      (fun b => (.alreadyEnded, historicalBase b))
  else if q == .income || measuredFranchise x then
    x.currentNet.map (fun s => (.current,s))
  else some (.registrationOnly, historicalBase 0)

def Measure (x : CaliforniaYear) (q : Levy) (year : MeasureYear) (b : Base) : Prop :=
  let old := CountAtExit x ∧ q ≠ .income
  match year with
  | .current => ¬old ∧ (q = .income ∨ UnderTwo x) ∧ x.currentNet = some b
  | .alreadyEnded => old ∧ ∃ c n, x.lastCessation = some c ∧
       c.cessationYearNetAfterAdjustmentsCents = some n ∧ b = historicalBase n
  | .registrationOnly => ¬old ∧ q ≠ .income ∧ ¬UnderTwo x ∧ b = historicalBase 0

theorem applicable_year (x : CaliforniaYear) (q : Levy) (a : MeasureYear) (b : Base) :
    measure x q = some (a,b) ↔ Measure x q a b := by
  cases a <;> simp only [Measure, ← only_untaxed_cessation, ← (change_year x).1]
  all_goals by_cases income : q = .income <;>
    cases old : outstanding x <;> cases now : measuredFranchise x <;>
    simp [measure, income, old, now, Option.map_eq_some_iff, Option.bind_eq_some_iff] <;> grind

structure Charge where
  measuredYear : MeasureYear
  chapter : Basis
  calculation : Amounts
  deriving Repr, ToJson, DecidableEq

def amount (x : CaliforniaYear) (q : Levy) : Option Charge :=
  (measure x q).map fun (y,b) =>
    ⟨y,if q == .income then .chapter3 else .chapter2,computeAmounts x.industry x.minimum (q != .income) b⟩

def TaxDue (x : CaliforniaYear) (q : Levy) (c : Charge) :=
  (c.chapter = if q = .income then Basis.chapter3 else Basis.chapter2) ∧
  ∃ b, Measure x q c.measuredYear b ∧ AmountsDue x.industry x.minimum (q != .income) b c.calculation

theorem charged_amount (x : CaliforniaYear) (q : Levy) (c : Charge) :
    amount x q = some c ↔ TaxDue x q c := by
  cases c
  simp [TaxDue, ← applicable_year, ← greater_charge, amount, Option.map_eq_some_iff]
  grind

def netGaps := "Current taxable California net income or untaxed cessation-year net income"

def runCharge (q : Levy) (x : CaliforniaYear) : Outcome Charge :=
  requireFacts (taxRecords x) chapterGaps <|
    if reached x q then finding netGaps (amount x q) else .outside

def LawCharge (q : Levy) (x : CaliforniaYear) (v : Outcome Charge) :=
  Supported (taxRecords x) chapterGaps
    ((¬Chargeable x q ∧ v = .outside) ∨ (Chargeable x q ∧ Finding netGaps (TaxDue x q) v)) v

theorem annual_tax (q : Levy) (x : CaliforniaYear) (v : Outcome Charge) :
    runCharge q x = v ↔ LawCharge q x v := by
  unfold runCharge LawCharge
  apply supported Iff.rfl
  rw [← reaches_taxpayer, ← found (charged_amount x q)]
  cases reached x q <;> simp [eq_comm]

def endedCalifornia (i : Industry) : CaliforniaYear :=
  let m := fromOutside.minimum
  let opened := California.Date.mk 2010 7 1
  let closed := California.Date.mk 2025 5 1
  let stopped := California.Date.mk 2024 11 30
  let enrollment := Enrollment.mk false opened (some closed) (some opened) (some stopped)
  ⟨{m with enrollments := [enrollment]},i,.chapter2,some opened,false,none,
    some ⟨stopped,false,false,some 2500000⟩,
    some ⟨.foreignWithdrawal,⟨2025,4,25⟩,some closed⟩⟩

def sampleCharge : Levy → CaliforniaYear
  | .ordinary => activeCalifornia nonfinancial
  | .financial => activeCalifornia financial
  | .bank => activeCalifornia bank
  | .dissolveOrdinary => endedCalifornia nonfinancial
  | .dissolveFinancial => endedCalifornia financial
  | .income => fromOutside

def levyRule (q : Levy) : Rule :=
  rule (LawCharge q) (runCharge q) (annual_tax q) (sampleCharge q)

theorem amounts_preserve_fractions :
    let x := {activeCalifornia nonfinancial with currentNet := some ⟨0,1000001,[]⟩}
    runCharge .ordinary x = .ordinary ⟨.current,.chapter2,⟨884,1000001,800,884000884,884000884⟩⟩ ∧
    runCharge .income x = .outside ∧
    runCharge .income fromOutside = .ordinary ⟨.current,.chapter3,⟨884,100000,0,88400000,88400000⟩⟩ :=
  by decide +kernel

theorem inactive_source_after_cessation :
    runCharge .income ceasedLastPeriod = .ordinary ⟨.current,.chapter3,⟨884,100000,0,88400000,88400000⟩⟩ ∧
    runCharge .ordinary ceasedLastPeriod = .outside := by decide +kernel

theorem protected_trade_still_has_a_floor :
    let m := {fromOutside.minimum with contact := {fromOutside.minimum.contact with nexus := agentSales}}
    let x := {fromOutside with
      minimum := m, lastIncomeRegime := .none, currentNet := some ⟨1200000,0,[.forCustomer true true true]⟩}
    runCharge .ordinary x = .ordinary ⟨.current,.chapter2,⟨884,0,800,0,800000000⟩⟩ ∧
    runCharge .ordinary {x with currentNet := none} = .needs netGaps := by decide +kernel

theorem withdrawal_once :
    let x := endedCalifornia financial
    runCharge .dissolveFinancial x = .ordinary ⟨.alreadyEnded,.chapter2,⟨1084,2500000,800,2710000000,2710000000⟩⟩ ∧
    runCharge .dissolveFinancial {x with lastCessation := x.lastCessation.map fun c =>
      {c with alreadyIncludedInTaxMeasure := true}} =
      .ordinary ⟨.registrationOnly,.chapter2,⟨1084,0,800,0,800000000⟩⟩ := by decide +kernel

end TaxLaw.CheckCorporate
