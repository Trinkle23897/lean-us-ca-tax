import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalTips
import TaxLaw.CheckFederalStandard

namespace TaxLaw.CheckFederalPay
open Lean StatutoryCheck

open CheckFederalSenior
open CheckFederalTips (Work)

-- Each period is for one employee under 29 USC 207. A regular
-- overtime statement includes only the FLSA hours. A separately
-- computed period supports special §7 schedules and fractional hours.
inductive Earnings where
  | simpleWorkweek (wholeHours regularHourlyCents actualPremiumCents : Nat)
  | statement (kind : ExtraPay.PayLine) (payCents : Nat)
  | otherSection7Period (section7RequiredCents regularComponentCents actualPremiumCents : Nat)
  | exemptOrStateOnly | unpaidCompTime | qualifiedTip
  deriving Repr, ToJson, FromJson

inductive PayRecord where
  | furnishedW2 | furnishedNEC | furnishedMISC | absent
  deriving Repr, DecidableEq, ToJson, FromJson

structure Overtime where
  evidence : PayRecord
  earnings : Earnings
  deriving Repr, ToJson, FromJson

-- Preserve twelfths of a cent through the aggregate, including the
-- approved one-third and one-quarter reconstructions for 2025.
def premium (p : Overtime) : Nat :=
  if p.evidence == .absent then 0 else match p.earnings with
  | .simpleWorkweek h r paid => min (12*paid) (6*((h-40)*r))
  | .statement k v => ExtraPay.premium ⟨true,true,false,k,v⟩
  | .otherSection7Period due normal paid => 12 * min paid (due-normal)
  | _ => 0

def belowRequired (e : Earnings) : Nat :=
  match e with
  | .simpleWorkweek hours rate paid =>
    let halfRateUnits := (hours*rate - 40*rate)
    if 2*paid ≤ halfRateUnits then paid*12 else halfRateUnits*6
  | .statement k v =>
    12*v / (match k with
      | .requiredPremium => 1 | .entireTimeAndHalf => 3 | .premiumDouble => 2 | .entireDouble => 4)
  | .otherSection7Period required regular paid =>
    if regular ≥ required then 0 else if regular+paid ≤ required then paid*12 else 12*(required-regular)
  | _ => 0

def premiumDue (p : Overtime) : Nat :=
  if p.evidence ∈ [PayRecord.furnishedW2,.furnishedNEC,.furnishedMISC] then belowRequired p.earnings else 0

theorem paid_and_required (p : Overtime) : premium p = premiumDue p := by
  have recd : (p.evidence ∈ [PayRecord.furnishedW2,.furnishedNEC,.furnishedMISC]) ↔
      p.evidence ≠ .absent := by cases p.evidence <;> simp
  simp only [premium,premiumDue,recd,beq_iff_eq]
  by_cases h : p.evidence = .absent
  · simp [h]
  simp only [h,ne_eq,not_false_eq_true,↓reduceIte]
  cases p.earnings with
  | simpleWorkweek h r a =>
    simp only [belowRequired,Nat.sub_mul]
    split <;> omega
  | otherSection7Period due regular a =>
    simp only [belowRequired]
    split <;> (try split) <;> omega
  | statement k a => cases k <;> simp [ExtraPay.premium,belowRequired] <;> omega
  | exemptOrStateOnly | unpaidCompTime | qualifiedTip => rfl

structure Worker where
  employmentAndTrades : List Work
  overtime : List Overtime
  deriving Repr, ToJson, FromJson

inductive Category where
  | tipsStrict | tips2025 | overtime
  deriving Repr, DecidableEq

def receipts (w : Worker) (c : Category) : Nat :=
  match c with
  | .overtime => (w.overtime.map premium).sum
  | _ => 12*(w.employmentAndTrades.map (CheckFederalTips.amount (c == .tips2025))).sum

noncomputable def earned (w : Worker) : Category → Nat
  | .overtime => (w.overtime.map premiumDue).sum
  | .tips2025 => (w.employmentAndTrades.map (CheckFederalTips.serviceAmount true)).sum*12
  | .tipsStrict => (w.employmentAndTrades.map (CheckFederalTips.serviceAmount false)).sum*12

theorem separated_sources (w : Worker) (c : Category) : receipts w c = earned w c := by
  have h := funext paid_and_required
  have t (b : Bool) := funext (CheckFederalTips.limit_each_trade b)
  have b : (Category.tipsStrict == Category.tips2025) = false := by decide
  cases c <;> simp [receipts,earned,h,t,b,Nat.mul_comm]

structure Facts where
  persons : Profile
  income : Income
  payroll : Worker
  spousePayroll : Worker
  deriving Repr, ToJson, FromJson

def reported (x : Facts) (c : Category) : Nat :=
  if married x.persons && !joint x.persons then 0 else
    (if x.persons.taxpayer.numberOnReturn.workNumber then receipts x.payroll c else 0) +
    (if joint x.persons && x.persons.spouse.any (fun s => s.adult.numberOnReturn.workNumber)
      then receipts x.spousePayroll c else 0)

noncomputable def aggregate (x : Facts) (c : Category) : Nat := by
  classical
  let p := x.persons
  let ssn := fun (a : Adult) => a.numberOnReturn ∈
    [NumberOnReturn.citizenSSNByDeadline,.employmentSSNByDeadline]
  exact if p.filing = .mfj ∨ p.household.unionAtMeasurement ≠ .marriage ∨
      CheckFederalMarriage.conditionsB p.household then
    (if p.filing = .mfj ∧ ∃ s, p.spouse = some s ∧ ssn s.adult then earned x.spousePayroll c else 0) +
    (if ssn p.taxpayer then earned x.payroll c else 0) else 0

theorem aggregate_exact (x : Facts) (c : Category) : reported x c = aggregate x c := by
  classical
  simp only [reported,aggregate,married,joint,NumberOnReturn.workNumber,separated_sources,
    ← CheckFederalMarriage.apart_exact]
  cases x.persons.spouse <;> simp <;> grind

def reduction (i : Income) (j : Bool) :=
  let start := if j then 30000000 else 15000000
  120000 * ((modified i - start).toNat / 100000)

def allowance (x : Facts) (c : Category) :=
  let j := joint x.persons
  let maxCents := if !j && c == .overtime then 1250000 else 2500000
  min (reported x c) (12*maxCents) - reduction x.income j

noncomputable def allowed (x : Facts) (c : Category) : Nat :=
  let excessThousands := (modified x.income).toNat/100000 - if x.persons.filing = .mfj then 300 else 150
  let limited := if c ≠ .overtime ∨ x.persons.filing = .mfj
    then min 30000000 (aggregate x c) else min 15000000 (aggregate x c)
  ( (limited : Int) - (excessThousands : Int)*120000).toNat

theorem full_steps_after_cap (x : Facts) (c : Category) : allowance x c = allowed x c := by
  simp only [allowance,allowed,aggregate_exact,reduction,joint]
  by_cases f : x.persons.filing = .mfj <;> by_cases b : c = .overtime <;> simp [f,b] <;> omega

structure Amount where
  beforeSSTBTransitionTwelfths : Nat
  allowed2025Twelfths : Nat
  roundedCents : Nat
  deriving Repr, DecidableEq, ToJson

def resolve (tips : Bool) (x : Facts) : Amount :=
  let n := allowance x (if tips then .tips2025 else .overtime)
  ⟨allowance x (if tips then .tipsStrict else .overtime),n,(n+6)/12⟩

def dataOK (tips : Bool) (x : Facts) :=
  profileOK x.persons && (!tips || ((x.payroll.employmentAndTrades ++
    x.spousePayroll.employmentAndTrades).all Work.valid))

def missingPay := "Verify the 2025 return, ownership fractions and deductions from receipts"

def run (tips : Bool) (x : Facts) : Outcome Amount :=
  if !dataOK tips x then .needs missingPay
  else if married x.persons && !joint x.persons then .outside
  else .ordinary (resolve tips x)

def law (tips : Bool) (x : Facts) (y : Outcome Amount) : Prop :=
  (dataOK tips x = false ∧ y = .needs missingPay) ∨
  (dataOK tips x = true ∧
    (married x.persons = true ∧ x.persons.filing ≠ .mfj ∧ y = .outside ∨
     (married x.persons = false ∨ x.persons.filing = .mfj) ∧
       let a := allowed x (if tips then .tipsStrict else .overtime)
       let b := allowed x (if tips then .tips2025 else .overtime)
       ∃ cents, 12*cents ≤ b+6 ∧ b < 12*cents+6 ∧ y = .ordinary ⟨a,b,cents⟩))

theorem agrees (tips : Bool) (x : Facts) (y : Outcome Amount) : run tips x = y ↔ law tips x y := by
  have r (m n : Nat) : 12*n ≤ m+6 ∧ m < 12*n+6 ↔ n = (m+6)/12 := by omega
  simp only [run,law,resolve,joint,full_steps_after_cap]
  simp only [← and_assoc,r]
  grind

-- Populate §§224–225 on the same §63 return to avoid duplicating
-- wages in gross income. The return carries the shared MAGI facts.
def complete (x : CheckFederalStandard.Return) (first second : Worker) : Outcome CheckFederalStandard.Result :=
  let pay : Facts := ⟨x.persons,x.income,first,second⟩
  let d := {x.deductions with
    tips224Cents := (resolve true pay).roundedCents
    overtime225Cents := (resolve false pay).roundedCents}
  if dataOK true pay then CheckFederalStandard.run (.individual {x with deductions := d})
  else .needs missingPay

def dual : Facts :=
  ⟨couple,highIncome,⟨[⟨[CheckFederalTips.cafe],none,true⟩],
     [⟨.furnishedW2,.simpleWorkweek 46 2400 14400⟩]⟩,
    ⟨[],[⟨.furnishedW2,.statement .entireTimeAndHalf 300001⟩,⟨.furnishedW2,.qualifiedTip⟩]⟩⟩

theorem first_thousand_and_flsa :
    resolve true dual = ⟨0,9000000,750000⟩ ∧
    resolve false dual = ⟨1286404,1286404,107200⟩ ∧
    (resolve true {dual with income := {dual.income with grossCents := 29999999}}).roundedCents = 750000 ∧
    (resolve true {dual with income := {dual.income with grossCents := 30000000}}).roundedCents = 740000 ∧
    complete CheckFederalStandard.disaster dual.payroll dual.spousePayroll =
      .ordinary (.individual ⟨false,false,3630000,4200000,60000000,400000,1441280000,false⟩) := by decide +kernel

theorem tips_agree (x : Facts) (y : Outcome Amount) : run true x = y ↔ law true x y := agrees true x y
theorem overtime_agrees (x : Facts) (y : Outcome Amount) : run false x = y ↔ law false x y := agrees false x y

def tips : Rule := rule (law true) (run true) tips_agree dual
def overtime : Rule := rule (law false) (run false) overtime_agrees dual

end TaxLaw.CheckFederalPay
