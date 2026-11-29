import TaxLaw.CaseFees
import TaxLaw.InjuryCompensation
namespace TaxLaw.OrdinaryBase
open Lean
open HealthPay Definitions
structure Damaged where
  amount : Nat
  kind : Damages
  priorUS : Nat
  noUSbenefit : Nat
  priorCA : Nat
  noCAbenefit : Nat
  deriving Repr,ToJson,FromJson
def medicalSide (ca : Bool) (x : Damaged) : Compensation :=
  ⟨.damages x.kind,x.amount,if ca then x.priorCA else x.priorUS,
    if ca then x.noCAbenefit else x.noUSbenefit⟩
def freeDamage (ca : Bool) (x : Damaged) :=
  let a := medicalSide ca x
  section104 a + a.under111
def damageTaxed (ca : Bool) (x : Damaged) := HealthPay.taxable (medicalSide ca x)

theorem full_damage (x : Damaged) (c : Bool) (v : verified (medicalSide c x)) :
    damageTaxed c x + freeDamage c x = x.amount := by
  have b := no_both_benefits (medicalSide c x) v
  have cap : value (medicalSide c x).amount (medicalSide c x).form ≤ x.amount := by
    simp [value,medicalSide]; grind
  simp only [freeDamage,damageTaxed,HealthPay.taxable]
  change x.amount-_-_+_ = _
  omega

structure CaseItem where
  lineKey : Nat
  basis : Action
  ordinaryIncludedBeforeFees : Nat
  judgments : List Damaged
  reportedWagesInThisAward : Nat
  feesPaidThisYear : Nat
  eligibleUSAfterAllocations : Nat
  eligibleCAAfterAllocations : Nat
  unusedCAFeesAllEligibleAsMisc : Bool
  deriving Repr,ToJson,FromJson
def checkedCase (x : CaseItem) :=
  x.eligibleUSAfterAllocations ≤ x.feesPaidThisYear && x.eligibleCAAfterAllocations ≤ x.feesPaidThisYear &&
    x.judgments.all (fun d => verified (medicalSide true d) && verified (medicalSide false d))
def includedAward (state : Bool) (x : CaseItem) :=
  x.ordinaryIncludedBeforeFees + x.reportedWagesInThisAward + (x.judgments.map (damageTaxed state)).sum
def lawCharge (state : Bool) (x : CaseItem) :=
  if state then x.eligibleCAAfterAllocations else x.eligibleUSAfterAllocations
def feePortion (state : Bool) (x : CaseItem) :=
  fees state ⟨x.basis,includedAward state x,lawCharge state x⟩
def miscRemaining (x : CaseItem) :=
  if x.unusedCAFeesAllEligibleAsMisc then lawCharge true x - feePortion true x else 0

-- Additional ordinary nonwage entry, net of the above-line
-- adjustment. Box 1 wages, including back pay, appear exactly once.
def additions (ca : Bool) (x : CaseItem) : Int :=
  (includedAward ca x : Int)-feePortion ca x-x.reportedWagesInThisAward

theorem charge_limits (x : CaseItem) (ca : Bool) (v : checkedCase x) :
    additions ca x + x.reportedWagesInThisAward + feePortion ca x = includedAward ca x ∧
    0 ≤ additions ca x+x.reportedWagesInThisAward ∧
    feePortion true x+miscRemaining x ≤ x.feesPaidThisYear := by
  have cap (b : Bool) : feePortion b x ≤ min (includedAward b x) (lawCharge b x) := by
    simp only [feePortion,fees]; grind
  have a := cap ca
  have b := cap true
  have c : lawCharge true x ≤ x.feesPaidThisYear := by
    simp only [checkedCase,Bool.and_eq_true,decide_eq_true_eq] at v
    exact v.1.2
  unfold additions miscRemaining; grind
end TaxLaw.OrdinaryBase
