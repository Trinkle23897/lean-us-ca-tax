import TaxLaw.CheckStateSchedule

namespace TaxLaw.CheckStateIncome
open StatutoryCheck CheckStateSchedule Lean California

/-- A single loss year with some nonresidence. Compute its allocation
    before summing, to avoid applying another year's unused allowance. -/
structure CarryLoss where
  otherwiseAllowed : Nat
  amountForResidentPeriod : Nat
  californiaAmountForNonresidentPeriod : Nat
  deriving Repr, FromJson, ToJson

def claim (a : CarryLoss) :=
  min a.otherwiseAllowed (a.amountForResidentPeriod + a.californiaAmountForNonresidentPeriod)

def Admissible (a : CarryLoss) (v : Nat) : Prop :=
  v ≤ a.otherwiseAllowed ∧ v ≤ a.amountForResidentPeriod + a.californiaAmountForNonresidentPeriod

theorem annual_loss_ceiling (a : CarryLoss) (v : Nat) :
    claim a = v ↔ Admissible a v ∧ ¬Admissible a (v+1) := by
  unfold claim Admissible
  omega

structure CaliforniaIncome where
  /-- Absent for a full-year nonresident. Includes worldwide items. -/
  residentPeriod : Option Int
  nonresidentPeriodCurrentCalifornia : Int
  nonresidentPeriodDeferredComputedAsAlwaysNonresident : Int
  /-- Only loss years subject to §17041(i)(2). Keep these amounts
      out of the preceding three inputs. -/
  carryLosses : List CarryLoss
  deriving Repr, FromJson, ToJson

def californiaAGI (s : CaliforniaIncome) : Int :=
  s.residentPeriod.getD 0 + s.nonresidentPeriodCurrentCalifornia +
    s.nonresidentPeriodDeferredComputedAsAlwaysNonresident - (s.carryLosses.map claim).sum

def location : Option CaliforniaIncome → Residence
  | none => .resident
  | some s => if s.residentPeriod.isSome then .partYear ⟨californiaAGI s,0⟩
    else .nonresident ⟨californiaAGI s,0⟩

structure Return where
  kind : ReturnKind
  agiAsResidentIncludingPriorYears : Int
  apportionedIncome : Option CaliforniaIncome
  fullDeduction : Nat
  itemizing : Bool
  child3800 : Option ChildTax
  incomesElected3803 : List Nat
  deriving Repr, FromJson, ToJson

def totalTI (q : Return) := (q.agiAsResidentIncludingPriorYears - q.fullDeduction).toNat

def childAdjustment (q : Return) (base : Int) :=
  let t := (q.child3800.map fun a => childTax a (status q.kind) (totalTI q) q.itemizing).getD base
  t + ((q.incomesElected3803.filterMap parentElection).map Prod.snd).sum

structure Liability where
  totalTaxable : Nat
  wholeTax : Int
  californiaAdjustedGross : Int
  californiaDeduction : Int
  californiaTaxable : Int
  ordinaryBeforeCredits : Int
  ordinaryCreditSharePer10000 : Int
  deriving Repr, ToJson, DecidableEq

/-- Use the same allocation as the coupled California/federal return.
    The shares for deductions and credits have different denominators. -/
def assessment (q : Return) : Liability :=
  let whole := childAdjustment q (due q.kind (totalTI q))
  let a := allocate (location q.apportionedIncome) q.agiAsResidentIncludingPriorYears
    q.fullDeduction whole 0 0 0
  ⟨totalTI q,whole,a.agi,a.deduction,a.taxable,a.regular,a.exemptionShare⟩

def Taxable (q : Return) (v : Liability) : Prop :=
  let world := q.agiAsResidentIncludingPriorYears
  let deduction := Int.ofNat q.fullDeduction
  let net := pos (world-deduction)
  v.totalTaxable = totalTI q ∧
  (∃ t, OnReturn q.kind (totalTI q) t ∧ v.wholeTax = childAdjustment q t) ∧
  match q.apportionedIncome with
  | none => v.californiaAdjustedGross = world ∧ v.californiaDeduction = deduction ∧
      v.californiaTaxable = net ∧ v.ordinaryBeforeCredits = v.wholeTax ∧
      v.ordinaryCreditSharePer10000 = 10000
  | some s =>
      v.californiaAdjustedGross = californiaAGI s ∧
      v.californiaDeduction = portion deduction (share v.californiaAdjustedGross world) ∧
      v.californiaTaxable = pos (v.californiaAdjustedGross - v.californiaDeduction) ∧
      v.ordinaryCreditSharePer10000 = share v.californiaTaxable net ∧
      v.ordinaryBeforeCredits =
        portion v.californiaTaxable (if net ≤ 0 then 0 else nearest (10000 * v.wholeTax) net)

theorem resident_rate_source_base (q : Return) (v : Liability) :
    assessment q = v ↔ Taxable q v := by
  have loc (s : CaliforniaIncome) : (location (some s)).source? = some ⟨californiaAGI s,0⟩ := by
    simp [location]; split <;> rfl
  cases v
  cases e : q.apportionedIncome
  · simp [assessment,Taxable,← listed_or_scheduled,allocate,location,Residence.source?,e]; grind
  · simp [assessment,Taxable,← listed_or_scheduled,allocate,loc,e,Int.mul_comm]; grind

def supported (q : Return) :=
  let validRole := match q.kind with
    | .person _ lump short => q.child3800.isNone || !(lump || short)
    | _ => q.apportionedIncome.isNone && q.child3800.isNone && q.incomesElected3803.isEmpty
  validRole && q.incomesElected3803.all (fun n => (parentElection n).isSome) &&
    q.apportionedIncome.all (fun s =>
      (q.agiAsResidentIncludingPriorYears > 0 || californiaAGI s ≤ 0) &&
      (totalTI q > 0 || (assessment q).californiaTaxable ≤ 0))

def missing : Outcome Liability :=
  .needs "Verify the fiduciary base, the 3800/3803 facts or a nonpositive 540NR denominator."

def run (only540NR : Bool) (q : Return) : Outcome Liability :=
  if only540NR && q.apportionedIncome.isNone then .outside
  else if !supported q then missing else .ordinary (assessment q)

def Law (only540NR : Bool) (q : Return) (v : Outcome Liability) : Prop :=
  (only540NR ∧ q.apportionedIncome = none ∧ v = .outside) ∨
  ((¬only540NR ∨ q.apportionedIncome ≠ none) ∧
   ((¬supported q ∧ v = missing) ∨ (supported q ∧ ∃ a, Taxable q a ∧ v = .ordinary a)))

theorem agrees (nr : Bool) (q : Return) (v : Outcome Liability) :
    run nr q = v ↔ Law nr q v := by
  simp [run,Law,← resident_rate_source_base]
  grind

def split : Return :=
  ⟨.person .mfj false false,150000,
    some ⟨some 50000,27000,3000,[⟨12000,2000,3000⟩]⟩,25000,true,none,[]⟩

def incomeTax (only540NR : Bool) := rule (Law only540NR) (run only540NR) (agrees only540NR) split

theorem scope_and_family_return :
    run false split = .ordinary ⟨125000,4768,75000,12500,62500,2381,5000⟩ ∧
    run false {split with apportionedIncome := none} =
      .ordinary ⟨125000,4768,150000,25000,125000,4768,10000⟩ ∧
    run true {split with apportionedIncome := none} = .outside := by decide +kernel

end TaxLaw.CheckStateIncome
