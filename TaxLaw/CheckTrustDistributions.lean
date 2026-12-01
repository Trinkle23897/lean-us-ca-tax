import TaxLaw.CheckTrustResidence
import TaxLaw.TrustArrears
import TaxLaw.CheckAlternatives

namespace TaxLaw.CheckTrustDistributions
open Lean California StatutoryCheck CheckTrustResidence

structure Delinquency where
  taxableByFiduciaryOrBeneficiaryResidence : Bool
  distributable : Bool
  due : Date
  satisfiedOn : Option Date
  deriving Repr, ToJson, FromJson

/-- If distributable before the due date, the payment deadline controls.
    Otherwise tax still unpaid at the distribution must also have been late. -/
def Delinquency.passed (x : Delinquency) (p : Period) :=
  x.due.valid && civilDay x.due ≤ civilDay p.observedThrough &&
    x.satisfiedOn.all Date.valid

def Delinquency.late (x : Delinquency) (p : Period) :=
  x.satisfiedOn.all (fun d => max (civilDay x.due) (first p) < civilDay d)

def Delinquency.NotPaid (x : Delinquency) (i : Nat) : Prop :=
  ¬∃ day, x.satisfiedOn = some day ∧ civilDay day ≤ i

def Delinquency.Delinquent (x : Delinquency) (p : Period) : Prop :=
  x.NotPaid (civilDay x.due) ∧ (first p < civilDay x.due ∨ x.NotPaid (first p))

theorem both_clocks (x : Delinquency) (p : Period) :
    x.late p ↔ x.Delinquent p := by
  cases h : x.satisfiedOn <;> simp [Delinquency.late,Delinquency.Delinquent,Delinquency.NotPaid,h]
  omega

inductive Return where
  | recomputed (year withoutShare withShare : Nat)
  | nonresidentAllYear (year : Nat)
  deriving Repr, ToJson, FromJson

def Return.year : Return → Nat
  | .recomputed y .. | .nonresidentAllYear y => y

def Return.change : Return → Int
  | .recomputed _ old new => (new : Int)-old
  | .nonresidentAllYear _ => 0

structure Untaxed where
  unpaidBecauseContingent : Bool
  actualOrConstructiveReceipt : Bool
  priorAccumulationYears : Nat
  returns : Option (List Return)
  deriving Repr, ToJson, FromJson

def years (x : Untaxed) :=
  (List.range (1+TrustIncome.priorYears x.priorAccumulationYears)).map (fun i => 2025-i)

theorem equal_shares (x : Untaxed) :
    (years x).length = min 6 (1+x.priorAccumulationYears) ∧ 0 < (years x).length := by
  simp [years,TrustIncome.priorYears]; omega

def recompute (x : Untaxed) : Option Int := do
  let rows ← x.returns
  let some (.recomputed 2025 ..) := rows.head? | none
  if rows.map Return.year != years x then none else some (rows.map Return.change).sum

inductive Event where
  | residenceTax (facts : Delinquency)
  | contingent (facts : Untaxed)
  deriving Repr, ToJson, FromJson

structure Portion where
  period : Period
  incomeEvenIfMovedToCorpus : Nat
  californiaSources : Nat
  event : Event
  deriving Repr, ToJson, FromJson

inductive Request where
  | receipt (facts : Portion)
  | neededImplementingRegulation (ftbDeemsNecessary : Bool)
  deriving Repr, ToJson, FromJson

inductive Effect where
  | dueByBeneficiaryWhenDistributable (resident : Bool) (included : Nat)
  | ratable (numerator denominator : Nat) (taxYears : List Nat)
      (aggregateAdditionalTax : Option Int) (exclude665to668InCalifornia : Bool)
  | exclude665to668InCalifornia
  | prescribeRegulations
  deriving Repr, DecidableEq, ToJson

def allocation (excludeOnly : Bool) (q : Portion) (x : Untaxed) : Outcome Effect :=
  if excludeOnly then .special .exclude665to668InCalifornia else
  .special (.ratable q.incomeEvenIfMovedToCorpus (years x).length (years x) (recompute x) true)

def invalid : Outcome Effect := .needs "Check dates, departure and return order, and California source."
def unobserved : Outcome Effect := .needs "Residence depends on return during an unexpired twelve-month window."
def notDue : Outcome Effect := .needs "Establish the payment status at maturity and at distributability."

def charge (excludeOnly : Bool) (q : Portion) (resident : Bool) : Outcome Effect :=
  match q.event with
  | .residenceTax x =>
    if excludeOnly || !x.taxableByFiduciaryOrBeneficiaryResidence || !x.distributable then .outside
    else if !x.passed q.period then notDue
    else if !x.late q.period then .outside
    else .ordinary (.dueByBeneficiaryWhenDistributable resident
      (if resident then q.incomeEvenIfMovedToCorpus else q.californiaSources))
  | .contingent x =>
    if resident && x.unpaidBecauseContingent && x.actualOrConstructiveReceipt then
      allocation excludeOnly q x
    else .outside

def Charged (excludeOnly : Bool) (q : Portion) (home : Bool) (v : Outcome Effect) : Prop :=
  match q.event with
  | .residenceTax x =>
    let transfers := x.taxableByFiduciaryOrBeneficiaryResidence ∧ x.distributable ∧ ¬excludeOnly
    (¬transfers ∧ v = .outside) ∨ (transfers ∧ ¬x.passed q.period ∧ v = notDue) ∨
    (transfers ∧ x.passed q.period ∧
      ((¬x.Delinquent q.period ∧ v = .outside) ∨
       (x.Delinquent q.period ∧
        ((home ∧ v = .ordinary (.dueByBeneficiaryWhenDistributable true q.incomeEvenIfMovedToCorpus)) ∨
         (¬home ∧ v = .ordinary (.dueByBeneficiaryWhenDistributable false q.californiaSources))))))
  | .contingent x =>
    let covered := x.unpaidBecauseContingent ∧ x.actualOrConstructiveReceipt ∧ home
    (¬covered ∧ v = .outside) ∨ (covered ∧
      ((excludeOnly ∧ v = .special .exclude665to668InCalifornia) ∨ (¬excludeOnly ∧
        v = .special (.ratable q.incomeEvenIfMovedToCorpus (min 6 (1+x.priorAccumulationYears))
          (years x) (recompute x) true))))

theorem liability (e : Bool) (q : Portion) (b : Bool) (v) : charge e q b = v ↔ Charged e q b v := by
  cases h : q.event
  case residenceTax x => cases b <;> simp [charge,Charged,h,← both_clocks] <;> grind
  case contingent x => simp [charge,Charged,h,allocation,(equal_shares x).1]; grind

def ready (q : Portion) := valid q.period && q.californiaSources ≤ q.incomeEvenIfMovedToCorpus

/-- An open residence window matters only if it can change the result. -/
def undecided (e : Bool) (q : Portion) :=
  if charge e q false = charge e q true then charge e q true else unobserved

def run (e : Bool) : Request → Outcome Effect
  | .neededImplementingRegulation req => if !e && req then .ordinary .prescribeRegulations else .outside
  | .receipt q =>
    if !ready q then invalid else
      liftAnswer (status q.period) (charge e q) (undecided e q)

def Law (e : Bool) (req : Request) (v : Outcome Effect) : Prop :=
  match req with
  | .neededImplementingRegulation needed =>
    (needed ∧ ¬e ∧ v = .ordinary .prescribeRegulations) ∨ ((e ∨ ¬needed) ∧ v = .outside)
  | .receipt q => (¬ready q ∧ v = invalid) ∨
    (ready q ∧ ((∃ b, Status q.period b ∧ Charged e q b v) ∨
      (StillOpen q.period ∧ v = undecided e q)))

theorem agrees (e : Bool) (req : Request) (v) : run e req = v ↔ Law e req v := by
  cases req
  case neededImplementingRegulation => simp [run,Law]; grind
  case receipt q =>
    simp only [run,Law,← liability,← determined,← (residency q.period).2]
    cases status q.period <;> simp [liftAnswer] <;> grind

def samplePeriod := moving (some ⟨2026,2,28⟩) ⟨2026,3,2⟩
def untaxed : Portion := ⟨samplePeriod,120000,24000,.contingent ⟨true,true,10,none⟩⟩

def distributions (excludeOnly : Bool) : Rule :=
  rule (Law excludeOnly) (run excludeOnly) (agrees excludeOnly) (.receipt untaxed)

theorem presumed_resident_and_no_overlap :
    run false (.receipt untaxed) = .special (.ratable 120000 6 [2025,2024,2023,2022,2021,2020] none true) ∧
    run true (.receipt untaxed) = .special .exclude665to668InCalifornia := by decide +kernel

def dueAfter (onDay : Nat) : Portion :=
  ⟨moving none ⟨2026,3,1⟩,120000,24000,
    .residenceTax ⟨true,true,⟨2025,4,15⟩,some ⟨2025,4,onDay⟩⟩⟩

theorem nonresident_distributable_before_maturity :
    run false (.receipt (dueAfter 16)) = .ordinary (.dueByBeneficiaryWhenDistributable false 24000) ∧
    run false (.receipt (dueAfter 15)) = .outside ∧
    run true (.receipt (dueAfter 16)) = .outside := by decide +kernel

theorem later_payment_known_retroactively :
    let p := moving none ⟨2025,5,1⟩
    let debt : Delinquency := ⟨true,true,⟨2025,4,15⟩,some ⟨2025,5,2⟩⟩
    debt.passed p = true ∧ debt.late p = true := by decide +kernel

inductive Basis where
  | usePre1963WithoutInference
  | include1963Amendments
  deriving Repr, ToJson, DecidableEq

def basis (taxYearBeganIn : Nat) : Outcome Basis :=
  if taxYearBeganIn ≤ 1962 then .special .usePre1963WithoutInference else .ordinary .include1963Amendments

def Vintage (startYear : Nat) (v : Outcome Basis) : Prop :=
  (1963 ≤ startYear ∧ v = .ordinary .include1963Amendments) ∨
  (startYear < 1963 ∧ v = .special .usePre1963WithoutInference)

theorem vintage_agrees (year : Nat) (v) : basis year = v ↔ Vintage year v := by
  simp [basis,Vintage]; grind

def dateRule := rule Vintage basis vintage_agrees 2025

end TaxLaw.CheckTrustDistributions
