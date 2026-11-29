import TaxLaw.MinimumElection
import TaxLaw.CompanyChecks

namespace TaxLaw.Alt
open Lean SourceReading TaxCode.Individual

/-! Calendar year 2025 only. AFSI and carryovers below are *before*
    the §56A(d) deduction. The personal inputs use filing status
    determined under §§2 and 7703. Amounts in dollars. -/

def usPhasePercent (year : Nat) : Option Nat :=
  if year = 2025 then some 25 else if year = 2026 then some 50 else none

def displacedChildLimit (year : Nat) := decide (year ≥ 2018)

theorem exemption_window : usPhasePercent 2025 = some 25 ∧ usPhasePercent 2026 = some 50 ∧
    displacedChildLimit 2025 = true := by decide +kernel

/-- Lines 56, 58, 63 and 70 of 2025 Form 1041 Schedule I.
    Occupied brackets use the *regular* Schedule D worksheet. -/
structure Estate where
  amti : Int
  preferential : Nat
  including1250 : Nat
  occupiedZero : Nat
  occupied15 : Nat
  deriving ToJson, FromJson, Repr

def excessEstate16 (amti : Int) :=
  max 0 (16*amti - max 0 (16*30700-4*max 0 (amti-102500)))

def estateTax (t : Estate) : Nat :=
  let a := excessEstate16 t.amti
  let z := 3250-t.occupiedZero
  let m := 15900-z-t.occupied15
  let b := Capital.allocate a (16*t.preferential) (16*t.including1250) (16*z) (16*m)
  let q := C.rate2628 .single b.ordinary + 15*b.fifteen + 20*b.twenty+25*b.twentyFive
  (roundDollar (min q (C.rate2628 .single a)) 1600).toNat

theorem estate_exemption (n : Int) :
    (n ≤ 30700 → excessEstate16 n = 0) ∧
    (102500 + 4*30700 ≤ n → excessEstate16 n = 16*n) := by
  unfold excessEstate16; omega

inductive Taxpayer where
  | individual (amti : Int) (excluded911 : Nat) (reg alt : TaxCode.Forms.ScheduleD.Inputs)
  | trustOrEstate (t : Estate)
  | corporation (g : Corp.Group) (sOrRICorREIT : Bool) (afsi : Int) (bookLoss beatTax : Nat)

structure Assessment where
  taxpayer : Taxpayer
  grossRegular26WithoutAveraging : Nat
  excluded45_49_50_42 : Nat
  foreign27 : Nat
  minimumForeign59 : Nat

def eligible59 (g : Corp.Group) (excluded : Bool) := !excluded && Corp.applicable g

theorem corporate_exclusion (g : Corp.Group) : eligible59 g true = false := by rfl

def baseline (x : Assessment) :=
  let regular := x.grossRegular26WithoutAveraging - x.excluded45_49_50_42 - x.foreign27
  match x.taxpayer with
  | .corporation g excluded _ _ erosion => regular + if eligible59 g excluded then erosion else 0
  | _ => regular

def tentativeUS (x : Assessment) :=
  match x.taxpayer with
  | .individual a e regs alts =>
    (Foreign.tentative e (C.taxableExcessQ regs.filing a) regs alts).toNat-x.minimumForeign59
  | .trustOrEstate t => estateTax t-x.minimumForeign59
  | .corporation g excluded profit loss _ =>
    Corp.tentative (eligible59 g excluded) profit loss x.minimumForeign59

def additional55 (x : Assessment) := tentativeUS x-baseline x

theorem imposed_excess (x : Assessment) :
    (additional55 x = 0 ↔ tentativeUS x ≤ baseline x) ∧
    baseline x + additional55 x = max (baseline x) (tentativeUS x) := by
  unfold additional55; omega

def in55 (x : Assessment) := match x.taxpayer with
  | .individual _ e r a => r.filing == a.filing &&
    (e == 0 || (r.u1250 == 0 && r.r28 == 0 && a.u1250 == 0 && a.r28 == 0))
  | .trustOrEstate t => t.preferential ≤ t.including1250 |> decide
  | .corporation g _ _ _ _ => g.start ≥ 2020 && g.start + g.history.length == 2025 &&
      g.history.all (fun h => 1 ≤ h.months && h.months ≤ 12)

def imposedUS : Article "US:55" :=
  ⟨checked in55 (fun x => tentativeUS x ≤ baseline x) additional55 (fun _ => 0) additional55 (by
    intro x _; split
    · exact (imposed_excess x).1.mpr (of_decide_eq_true ‹_›)
    · rfl)⟩

end TaxLaw.Alt
