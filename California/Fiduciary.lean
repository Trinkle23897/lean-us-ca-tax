import California.Personal
import California.Enterprise

namespace California.Fiduciary
open Enterprise Lean

/-- 541 Schedule G, one nonnegative line item. First include CA source income
    in full. Apply the trustee ratio, then the noncontingent beneficiary ratio
    to the remaining out-of-state income (FTB's mixed-residency method). -/
-- RTC 17742 17743 17744
def allocateTrust (here elsewhere : Nat) (trustees beneficiaries : Factor) : Option Int :=
  if trustees.total = 0 ∨ trustees.here > trustees.total ∨ beneficiaries.here > beneficiaries.total
    then none else
  let first := nearest (elsewhere * trustees.here : Nat) trustees.total
  let second := if beneficiaries.total = 0 then 0
    else nearest (((elsewhere : Int) - first) * beneficiaries.here) beneficiaries.total
  some (here + first + second)

/-- Form 541 instructions, example for Schedule G. -/
theorem mixed_trust : allocateTrust 0 90000 ⟨1,3⟩ ⟨1,2⟩ = some 60000 := by decide +kernel

/-- Simple case in the instructions for 541 line 15b. No tax-exempt income.
    The only DNI exclusion is retained gain. Returns AMID, DNI, distribution
    deduction, and AGI. Solve the simultaneous equations before rounding. -/
-- RTC 17731
def distributionWorksheet (income costs retainedGain misc distributed : Nat) :
    Int × Int × Int × Int :=
  let remaining := pos (income - costs : Int)
  let dniBase := pos (remaining - retainedGain)
  let noDistribution := pos (misc - percent remaining 2)
  let unbounded := nearest (pos (100 * (misc : Int) - 2 * (remaining - dniBase))) 102
  let amid := if noDistribution ≥ dniBase then noDistribution
    else if distributed ≥ dniBase - unbounded then unbounded
    else pos (misc - percent (pos (remaining - distributed)) 2)
  let dni := pos (dniBase - amid)
  let allowed := min dni (distributed : Int)
  (amid, dni, allowed, remaining-allowed)

theorem ftb_smith :
    distributionWorksheet 35000 2000 20000 1500 17500 = (1078, 11922, 11922, 21078) :=
  by decide +kernel

/-- Uniqueness even if the three whole-dollar equations are imposed together. -/
theorem smith_unique (amid dni agi : Int) (h : amid = 1500 - percent agi 2)
    (d : dni = 13000 - amid) (a : agi = 33000 - dni) :
    amid = 1078 ∧ dni = 11922 ∧ agi = 21078 := by
  unfold percent nearest at h
  omega

inductive Kind where
  | estate | trust | disability
  deriving FromJson, ToJson, Repr

-- RTC 17733
def disabilityCredit (agi67e : Int) :=
  California.exemption {filing := .single, head := {age := 35}} false agi67e

def exemption (k : Kind) (finalDistribution : Bool) (agi67e : Int := 0) : Int :=
  if finalDistribution then 0 else match k with
    | .estate => 10
    | .trust => 1
    | .disability => disabilityCredit agi67e

structure Return541 where
  kind : Kind
  finalDistribution : Bool
  taxable : Nat
  esbtSIncome : Nat
  schedulePIncome : Int
  creditsAboveTMT : Nat := 0
  creditsBelowTMT : Nat := 0
  solarAgainstAMT : Nat := 0
  disabilityAGI? : Option Int := none
  deriving ToJson, FromJson, Repr

/-- Ordinary 541 liability. ESBT S income is separately taxed and included in
    behavioral health services tax. No MFS-specific income addition. -/
-- RTC 17041 17043 17062 17731 17733
def tax541 (x : Return541) :=
  let reg := schedule (bands .single) x.taxable
  let tmt := tentative .mfs x.schedulePIncome none
  let after := pos (reg - exemption x.kind x.finalDistribution (x.disabilityAGI?.getD 0))
  let above := aboveMinimum after tmt x.creditsAboveTMT
  pos (after - above - x.creditsBelowTMT) + portion x.esbtSIncome 1230 +
    pos (addAMT reg tmt - x.solarAgainstAMT) + behavioralHealth (x.taxable + x.esbtSIncome)

/-- Standalone filings require federal §67(e) AGI for the disability
    credit. Joint returns already provide this amount. -/
def checked541 (x : Return541) : Except String Int :=
  match x.kind, x.finalDistribution, x.disabilityAGI? with
  | .disability, false, none =>
       .error "Provide disabilityAGI under IRC 67(e) to phase out the credit under RTC 17733 and 17054.1."
  | _, _, _ => .ok (tax541 x)

/-- Distinct from the estate's *income*. Federal tax and the attributable
    allowable state credit must have been determined under the applicable law. -/
-- RTC 13301 13302
def estatePickup (federalWithout federalWith caCredit : Nat) :=
  min caCredit (federalWithout-federalWith)

-- RTC 16710
def gstPickup (credit eligibleOther gross : Nat) : Option Nat :=
  if eligibleOther > gross then none
  else if credit == 0 then some 0
  else if gross == 0 then none
  else some (credit - (nearest (credit * eligibleOther : Nat) gross).toNat)

theorem no_pickup_without_credit (before after other gross : Nat) (valid : other ≤ gross) :
    estatePickup before after 0 = 0 ∧ gstPickup 0 other gross = some 0 := by
  simp [estatePickup, gstPickup, show ¬ other > gross by omega]

end California.Fiduciary
