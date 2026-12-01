import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalStandard
import TaxLaw.TableReading
import TaxLaw.RatesCombined

namespace TaxLaw.CheckFederalOrdinary
open Lean StatutoryCheck

open TaxCode.Individual (Filing)
open TaxCode.Individual.C (line16Tax tcwCents scheduleCents)
open CheckFederalStandard (documented assess assessmentDue)

-- Form 1040 permits whole-dollar reporting. Income is the amount on
-- line 15 or a component referred back to line 16 by a worksheet.
inductive Owner where
  | individual (filing : Filing) (shortAccountingChange443a1 : Bool)
  | estate | trust
  deriving Repr, DecidableEq, ToJson, FromJson

structure Income where
  owner : Owner
  taxable : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Basis where
  | reported63 (income : Income)
  | deducted (facts : CheckFederalStandard.Return)
  deriving Repr, ToJson, FromJson

def fromReturn (r : CheckFederalStandard.Return) (net : Int) : Income :=
  ⟨.individual r.persons.filing r.shortDueToAccountingChange443a1,(net.toNat+5000)/10000⟩

def obtain : Basis → Option Income
  | .reported63 i => some i
  | .deducted r => if documented r then some (fromReturn r (assess r).signedTaxableHundredths) else none

noncomputable def chapter1 : Basis → Option Income
  | .reported63 i => some i
  | .deducted r => if documented r then some (fromReturn r (assessmentDue r).signedTaxableHundredths) else none

theorem taxable_basis (b : Basis) : obtain b = chapter1 b := by
  cases b <;> simp [obtain,chapter1,CheckFederalStandard.gross_and_adjusted]

def tableOwner : Basis → Option Filing
  | .reported63 ⟨.individual f false,_⟩ => some f
  | .reported63 _ => none
  | .deducted r => if r.shortDueToAccountingChange443a1 then none else some r.persons.filing

def verify := "Complete the section 63 taxable-income and election records"

structure TableAmount where
  section1TableDollars : Int
  deriving Repr, DecidableEq, ToJson

def run (b : Basis) : Outcome TableAmount :=
  match tableOwner b with
  | none => .outside
  | some f => match obtain b with
    | none => .needs verify
    | some i => if i.taxable < 100000 then .ordinary ⟨line16Tax f i.taxable⟩ else .outside

def law (b : Basis) (y : Outcome TableAmount) : Prop :=
  (tableOwner b = none ∧ y = .outside) ∨
    ∃ f, tableOwner b = some f ∧
      ((chapter1 b = none ∧ y = .needs verify) ∨
       ∃ i, chapter1 b = some i ∧ ((100000 ≤ i.taxable ∧ y = .outside) ∨
         ∃ n, i.taxable ≤ 99999 ∧ Printed.entry f i.taxable Printed.irs.lines = some n ∧ y = .ordinary ⟨n⟩))

theorem agrees (b : Basis) (y : Outcome TableAmount) : run b = y ↔ law b y := by
  simp only [run,law,taxable_basis]
  cases tableOwner b <;> simp [eq_comm]
  rename_i f
  cases chapter1 b <;> simp [eq_comm]
  rename_i i
  by_cases h : i.taxable < 100000
  · rw [Printed.federal f i.taxable (by omega) (by omega)]
    simp [h]
    grind
  · simp [h, show ¬i.taxable ≤ 99999 by omega, show 100000 ≤ i.taxable by omega]

-- The ordinary component of each capital-gain worksheet separately
-- calls for a lookup below $100,000 even when total income is higher.
def wholeDollars (cents : Int) := (cents+50)/100

def ordinary (owner : Owner) (t : Nat) : Int :=
  match owner with
  | .individual f false => line16Tax f t
  | .individual f true => wholeDollars (scheduleCents f t)
  | .estate | .trust => wholeDollars (Taxable.estateCents t)

def fiduciary (t : Nat) :=
  if t ≤ 3150 then 10*t
  else if t ≤ 11450 then 31500+24*(t-3150)
  else if t ≤ 15650 then 230700+35*(t-11450)
  else 377700+37*(t-15650)

def ordinaryDue (owner : Owner) (t : Nat) : Int :=
  match owner with
  | .individual f true => wholeDollars (PersonalLaw.steps (TaxCode.Individual.C.sched f) t)
  | .individual f false =>
    if t < 100000 then (Printed.entry f t Printed.irs.lines).getD 0
    else wholeDollars (tcwCents f t)
  | .estate | .trust => wholeDollars (fiduciary t)

set_option maxRecDepth 15000 in
theorem ordinary_exact (o : Owner) (t : Nat) : ordinary o t = ordinaryDue o t := by
  cases o with
  | estate | trust => simp only [ordinary,ordinaryDue,fiduciary,PersonalLaw.fiduciary_layers]
  | individual f short =>
    cases short <;> simp only [ordinary,ordinaryDue,PersonalLaw.schedule_layers]
    by_cases h : t < 100000
    · simp only [h,↓reduceIte, Printed.federal f t (by omega) (by omega),Option.getD_some]
    · rw [ite_eq_right h, TaxCode.Individual.C.tcw_eq_schedule f t (by omega)]
      simp only [line16Tax,show ¬(t:Int) < 100000 by omega,↓reduceIte,
        TaxCode.Individual.C.scheduleTax,TaxCode.Individual.roundDollar,wholeDollars]
      omega

def nearLimit := Basis.reported63 ⟨.individual .single false,99999⟩

theorem both_statuses_and_last_row :
    run (.reported63 ⟨.individual .qss false,17000⟩) = .ordinary ⟨1703⟩ ∧
    run (.reported63 ⟨.individual .mfs false,17000⟩) = .ordinary ⟨1805⟩ ∧
    run (.reported63 ⟨.individual .single false,100000⟩) = .outside ∧
    run (.deducted {CheckFederalStandard.disaster with shortDueToAccountingChange443a1 := true}) = .outside := by
  decide +kernel

def table := rule law run agrees nearLimit

end TaxLaw.CheckFederalOrdinary
