import TaxLaw.BenefitIncome
import TaxLaw.CollegeBasis

namespace TaxLaw.Pension
open SourceReading TaxCode.Individual

theorem conservation (x : Contract) (b : Nat) :
    let y := settlement x b
    y.recoveredUS + y.remainingUS = unrecovered x ∧
    y.recoveredUS + y.federalPension = receipts x ∧
    y.recoveredCAExtra ≤ y.federalPension ∧
    y.remainingCAExtra + y.recoveredCAExtra = b := by
  simp only [settlement,taxFree,recover]
  split <;> omega

theorem older_guarantee (x : Contract) (age : 75 ≤ x.ageAtStart)
    (five : 60 ≤ x.guaranteedMonths) : simple x = false := by
  simp [simple, Nat.not_lt.mpr age, Nat.not_lt.mpr five]

/-- The general rule, after 1986, where the numerator (including
    §72(c)(2) refund adjustment) and expected return are established. -/
def ratioExclusion (gross investment expected remaining : Nat) : Option Nat :=
  if expected = 0 then none else
    some (min gross (min remaining ((2*gross*investment+expected)/(2*expected))))

inductive Receipt
  | monthly (contract : Contract) (separateBasis : Nat)
  | general (gross adjustedCost expected remaining : Nat)
  | early (payment : Early.Withdrawal)

/-- Components of §72. Income before basis is established separately
    for non-annuity early withdrawals. Unknown actuarial inputs stay open. -/
def treatment (state : Bool) : Receipt → Option (Nat × Nat)
  | .monthly c b =>
    if simple c then
      let q := settlement c b
      some (q.federalPension - (if state then q.recoveredCAExtra else 0),0)
    else none
  | .general g cost expected left =>
    (ratioExclusion g cost expected left).map (fun a => (g-a,0))
  | .early w =>
    let t := Early.assess w
    if state then some (w.included-t.caExcludedBasis,(California.distributionTaxes t.stateEarly).toNat)
    else some (w.included,t.federalTax)

def annuities : Article "US:72" := ⟨direct (fun _ => true) (treatment false)⟩
def stateCost : Article "CA:17085" := ⟨direct (fun _ => true) (treatment true)⟩
def withheld : Article "CA:17085.7" :=
  ⟨direct Early.stateWaiver (fun x => (Early.assess x).caBase)⟩

theorem ftb_notice (w : Early.Withdrawal) (a : Early.underAge w)
    (year : 2000 ≤ w.paid.year) (reason : w.exception = .ftbNotice) :
    (Early.assess w).federalBase = w.included ∧ (Early.assess w).caBase = 0 := by
  simp [Early.assess,Early.exempt,Early.stateWaiver,year,reason,a]

theorem emergency_hold (w : Early.Withdrawal) (a : Early.underAge w)
    (v p c : Nat) (h : w.exception = .emergency true true v p c) (short : c < p) :
    Early.exempt w = 0 := by simp [Early.exempt,a,h,Nat.not_le.mpr short]

structure EligibleTransfer where
  school : School
  annual408AAfterIRAs : Nat

def regularized (e : EligibleTransfer) := cap e.school e.annual408AAfterIRAs
def tuition : Article "US:529" := ⟨Savings.tuition false⟩
def roth : Article "US:408A" :=
  ⟨direct (fun e : EligibleTransfer => regularized e == e.school.amount &&
    e.school.earnings ≤ e.school.amount)
    (fun e => (e.school.amount-e.school.earnings,e.school.earnings))⟩
def notRollover : Article "CA:17501" :=
  ⟨direct (fun e : EligibleTransfer => regularized e == e.school.amount &&
    e.school.earnings ≤ e.school.amount)
    (fun e => (e.school.earnings,(0:Nat)))⟩

theorem rollover_caps (s : School) (annual : Nat) :
    cap s annual ≤ s.amount ∧ cap s annual ≤ s.outsideFiveYears ∧
    cap s annual ≤ annual ∧ cap s annual ≤ 35000-s.priorRollovers := by
  simp only [cap]; split <;> omega

structure Extra where
  year : Nat
  disallowedByListedProvisions : Nat
  usedPrior : Nat
  taxableFederally : Nat

def extra (x : Extra) := recover x.taxableFederally (x.disallowedByListedProvisions-x.usedPrior)
def trust402 : Article "CA:17504" := ⟨direct (fun x => x.year < 1987) extra⟩
def worker403 : Article "CA:17506" := ⟨direct (fun x => x.year < 1987) extra⟩
def ira408 : Article "CA:17507" :=
  ⟨direct (fun x => x.year ≥ 1982 && x.year < 1987) extra⟩

theorem repeated_recovery (a b n : Nat) :
    let x := recover a n
    let y := recover b x.balance
    x.used + y.used = (recover (a+b) n).used ∧ y.balance = n-(a+b) := by
  simp only [recover]; omega

theorem ftb_worksheet :
    (recover 800 6000) = ⟨0,800,5200⟩ := by decide +kernel

def smith : Contract := ⟨true,⟨2025,1,1⟩,65,.jointLives 65,0,31000,0,12,1200⟩
def bill (extraCost : Nat) : Personal.Input :=
  let h := {California.Examples.worker with
    filing := .mfj, head := {age := 65}, spouse := some {age := 65},
    wages := 0, taxableInterest := 50000}
  {base := {California.Examples.owner with household := h}, pension? := some (.pension smith extraCost)}

def transfer (earnings : Nat) : School :=
  ⟨⟨2010,2,1⟩,⟨2025,2,1⟩,true,9000,28000,7000,earnings⟩
def campus (e : Nat) : Personal.Input :=
  {Cases.baseline with pension? := some (.school (transfer e) true)}

def withdraw (r : Early.Relief) : Personal.Input :=
  {Cases.simple with withdrawal := some {Cases.retirement with exception := r}}

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem smith_publication :
    (settlement smith 0).anticipatedPayments = 310 ∧
    (settlement smith 0).recoveredUS = 1200 ∧
    (settlement smith 0).federalPension = 13200 ∧
    (Cases.result (bill 18000)).map (fun y => (y.federal.line.agi,y.california.worldAGI)) =
      some (63200,50000) := by decide +kernel

theorem exact_fifteen :
    let r := transfer 2000
    cap r 7000 = 7000 ∧ cap {r with opened := ⟨2010,2,2⟩} 7000 = 0 ∧
    cap {r with priorRollovers := 28001} 7000 = 6999 ∧
    (Cases.result (campus 2000)).map (fun t =>
      (t.federal.line.agi,t.california.worldAGI,t.california.otherTaxes)) =
      some (100000,102000,50) := by decide +kernel

theorem two_notices :
    let f := fun k => (Cases.result (withdraw k)).map
      (fun t => (t.federal.audit.earlyTax,t.california.otherTaxes))
    f .ordinary = some (5000,1080) ∧ f .irsLevy = some (0,0) ∧
    f .ftbNotice = some (5000,0) := by decide +kernel

theorem coverage_or_illness :
    let r := Cases.retirement
    Early.exempt {r with exception := .coverage 12 2025 59 1300} = 1300 ∧
    Early.exempt {r with exception := .coverage 12 2025 60 1300} = 0 ∧
    Early.exempt {r with exception := .terminal r.paid 84} = 20000 ∧
    Early.exempt {r with exception := .terminal r.paid 85} = 0 := by decide +kernel

theorem age_and_plan :
    let r := {Cases.retirement with birth := ⟨1976,5,2⟩}
    let p := {r with account := .employeePlan, exception := .publicSafety true r.paid 25}
    Early.exempt p = 20000 ∧ Early.exempt {p with account := .ira} = 0 ∧
    Early.exempt {p with exception := .publicSafety true r.paid 24} = 0 ∧
    Early.exempt {r with exception := .birthOrAdoption true ⟨2024,3,2⟩ 300} = 4700 ∧
    Early.exempt {r with exception := .birthOrAdoption true ⟨2024,3,1⟩ 300} = 0 := by decide +kernel

end TaxLaw.Pension
