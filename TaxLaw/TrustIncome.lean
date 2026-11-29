import California.Fiduciary
import TaxLaw.MinimumUS
import TaxLaw.DistributionReturn

namespace TaxLaw.TrustIncome
open Lean SourceReading
open California (Date)

inductive Kind where | estate | trust (required disability : Bool) | esbtS | exempt | owned
  deriving DecidableEq, Repr, ToJson, FromJson

def separate : Kind → Bool
  | .estate | .trust .. => true
  | _ => false

def individualDeduction : Kind → Nat
  | .estate => 600
  | .trust must disability => if disability then 5100 else if must then 300 else 100
  | _ => 0

def credit (x : Kind) (agi : Int) (final : Bool) : Nat :=
  if final then 0 else match x with
  | .estate => 10
  | .trust _ true => (California.exemption California.Examples.worker false agi).toNat
  | .trust _ false => 1
  | _ => 0

def exemptions : Article "US:642" := ⟨direct separate individualDeduction⟩
def taxCredit : Article "CA:17733" :=
  ⟨direct (fun _ => true) (fun x : Kind × Int × Bool => credit x.1 x.2.1 x.2.2)⟩

/-- 2025 Form 1041 schedule. Keep cents until final rounding. -/
def graduatedCents (d : Nat) :=
  d*10+(d-3150)*14+(d-11450)*11+(d-15650)*2

def regular (esbtS : Bool) (taxable preferential : Nat) :=
  let ordinary := taxable-preferential
  let first := if esbtS then ordinary*37 else graduatedCents ordinary
  let all := if esbtS then taxable*37 else graduatedCents taxable
  let capital := 15*(taxable - max ordinary 3250)+5*(taxable - max ordinary 15900)
  (min all (first+capital)+50)/100

def taxUS : Article "US:641" :=
  ⟨direct (fun q : Kind × Nat × Nat => separate q.1 || q.1 == .esbtS)
    (fun q => regular (q.1 == .esbtS) q.2.1 q.2.2)⟩
def localESBT : Article "CA:17731.5" := ⟨direct (fun k : Kind × Nat => k.1 == .esbtS)
  (fun q => (California.portion q.2 1230,credit q.1 0 false))⟩

theorem ordinary_monotone {x y : Nat} (p : x ≤ y) : graduatedCents x ≤ graduatedCents y := by
  unfold graduatedCents; omega

structure DNI where
  beforeDistributionAndExemption : Int
  allocatedCapitalGainRetained : Nat
  excludedNetCapitalLoss : Nat
  extraordinaryRetainedExcludable : Nat
  interestExemptNet : Nat
  abroadAndOtherModifications : Int

def disposable (x : DNI) :=
  (x.beforeDistributionAndExemption - x.allocatedCapitalGainRetained +
    x.excludedNetCapitalLoss - x.extraordinaryRetainedExcludable +
    x.interestExemptNet + x.abroadAndOtherModifications).toNat
def netIncome : Article "US:643" := ⟨direct (fun _ => true) disposable⟩

structure Gift where
  fixedAmountOrAsset : Bool
  onlyFromIncome : Bool
  installments : Nat
  qualifying642c : Bool
  previouslyIncluded : Bool

def noDistribution (x : Gift) :=
  x.previouslyIncluded || x.qualifying642c ||
    (x.fixedAmountOrAsset && !x.onlyFromIncome && 0 < x.installments && x.installments ≤ 3)

def elected (days : Nat) (us : Bool) := us && days > 0 && days ≤ 65

inductive Special where
  | bequest (x : Gift)
  | moveToPriorPeriod (dayOfNextYear : Nat) (validFederalChoice : Bool)
  | separateForDNI (eligibleIndependentUSShares : Bool)

def specialRules : Special → Bool
  | .bequest g => noDistribution g
  | .moveToPriorPeriod days yes => elected days yes
  | .separateForDNI s => s

def federalElections : Article "US:663" := ⟨direct (fun _ => true) specialRules⟩
def stateElections : Article "CA:17752" := ⟨direct (fun _ => true) specialRules⟩

structure Distribution where
  kind : Kind
  eligibleCharityTerms : Bool
  distributedCorpus : Bool
  requiredCurrent : Nat
  otherEligible : Nat
  dni : Nat
  exemptInDNI : Nat
  deriving Repr, ToJson, FromJson

def simple (x : Distribution) :=
  match x.kind with
  | .trust allIncome _ => allIncome && !x.eligibleCharityTerms && !x.distributedCorpus && x.otherEligible == 0
  | _ => false

structure Paid where
  requiredFirst : Nat
  otherSecond : Nat
  exemptShare : Nat
  taxableK1 : Nat
  notCarriedByDNI : Nat
  deriving DecidableEq, Repr, ToJson

/-- Proportionate character, single beneficiary. No tax-exempt
    expense, charitable allocation or governing-instrument override. -/
def pass (x : Distribution) :=
  let a := min x.dni x.requiredCurrent
  let b := min (x.dni-a) x.otherEligible
  let n := a+b
  let e := min n (DRD.ratio x.exemptInDNI x.dni n)
  Paid.mk a b e (n-e) (x.requiredCurrent+x.otherEligible-n)

def limit (plain : Bool) (x : Distribution) :=
  separate x.kind && simple x == plain && !x.eligibleCharityTerms && x.exemptInDNI ≤ x.dni

def deduction (plain : Bool) := direct (limit plain) (fun x => (pass x).taxableK1)
def included (plain : Bool) := direct (limit plain) pass

def deduction651 : Article "US:651" := ⟨deduction true⟩
def shares652 : Article "US:652" := ⟨included true⟩
def deduction661 : Article "US:661" := ⟨deduction false⟩
def shares662 : Article "US:662" := ⟨included false⟩

theorem current_first (x : Distribution) :
    let p := pass x
    p.exemptShare+p.taxableK1 = min x.dni (x.requiredCurrent+x.otherEligible) ∧
    (p.otherSecond > 0 → p.requiredFirst = x.requiredCurrent) ∧
    p.taxableK1+p.exemptShare+p.notCarriedByDNI = x.requiredCurrent+x.otherEligible := by
  simp only [pass]; omega

theorem separate_benchmarks :
    noDistribution ⟨true,false,3,false,false⟩ = true ∧
    noDistribution ⟨true,true,3,false,false⟩ = false ∧
    credit .esbtS 0 false = 0 ∧ regular false 15650 0 = 3777 := by decide +kernel

end TaxLaw.TrustIncome
