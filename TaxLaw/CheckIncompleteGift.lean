import TaxLaw.CheckTrustElections
import TaxLaw.CheckAlternatives
import TaxLaw.TrustReceipt

namespace TaxLaw.CheckIncompleteGift
open Lean StatutoryCheck CheckTrustElections Listed ReceiptsLaw

structure EarlyPayment where
  carry : Carry
  qualifying501c3Recipient : Bool
  recipientIsCRT : Bool
  deriving Repr, ToJson, FromJson

def credited : Option EarlyPayment → Nat
  | some p => if p.qualifying501c3Recipient && !p.recipientIsCRT then carry p.carry else 0
  | none => 0

def Credited (p : Option EarlyPayment) (n : Nat) : Prop :=
  match p with
  | none => n = 0
  | some x => if x.qualifying501c3Recipient ∧ ¬x.recipientIsCRT then Carried x.carry n else n = 0

theorem credited_iff (p : Option EarlyPayment) (n : Nat) : credited p = n ↔ Credited p n := by
  cases p <;> simp [credited,Credited,← maximum_election] <;> grind

/-- One separable portion, one grantor and a calendar year. Amounts in a
    common unit, after the actual/deemed §17731 charitable allocation. -/
structure Owner where
  grantorOfThisPortion : Bool
  federalGrantorTrust : Bool
  dispositionIncomplete2511 : Bool
  charitableRemainderPortion664 : Bool
  caNongrantor : Bool
  timelyOriginalForm541 : Bool
  irrevocableResidentElectionInRequiredMannerFor2025 : Bool
  dni2025 : Nat
  eligible501c3DNIWithoutNextPayment : Nat
  earlyPayment : Option EarlyPayment
  grantorResidentAllYear : Bool
  incomeIfFullyGrantor : Nat
  caSourcePartIfFullyGrantor : Nat
  deriving Repr, ToJson, FromJson

def portion (x : Owner) (n : Nat) : ING :=
  ⟨2025,x.grantorOfThisPortion,!x.federalGrantorTrust,x.dispositionIncomplete2511,
    x.charitableRemainderPortion664,x.caNongrantor,
    x.timelyOriginalForm541 && x.irrevocableResidentElectionInRequiredMannerFor2025,
    x.dni2025,min x.dni2025 (x.eligible501c3DNIWithoutNextPayment + n),x.incomeIfFullyGrantor⟩

def figures (x : Owner) :=
  x.caSourcePartIfFullyGrantor ≤ x.incomeIfFullyGrantor &&
    x.eligible501c3DNIWithoutNextPayment ≤ x.dni2025 &&
    x.earlyPayment.all (fun p => valid p.carry && p.carry.dni == x.dni2025)

def Covered (x : Owner) : Prop :=
  x.grantorOfThisPortion ∧ x.dispositionIncomplete2511 ∧ ¬x.federalGrantorTrust ∧
    ¬x.charitableRemainderPortion664

theorem included_portion (x : Owner) (n : Nat) : ingCovered (portion x n) ↔ Covered x := by
  simp [Covered,ingCovered,portion,and_assoc]; grind

inductive Result where
  | grantor (worldIncome incomeTaxableHere : Nat) (distributionsUnder17745 : Bool)
  | residentTrust (ownIncomeTaxedWorldwide distributionsUnder17745 : Bool)
  | administration (residentNongrantor regulationsPermitted guidanceExemptGov11340 : Bool)
  deriving Repr, DecidableEq, ToJson

def liable (q : Owner) : Shift → Outcome Result
  | .outsideOwnerRule => .outside
  | .byGrantor amount => .ordinary (.grantor amount
      (if q.grantorResidentAllYear then amount else q.caSourcePartIfFullyGrantor) true)
  | .byResidentTrust => .special (.residentTrust true true)

private def amounts : Outcome Result := .needs "Reconcile 2025 DNI, early payments and source amounts."
private def noBasis : Outcome Result := .needs "Resolve the 90 percent condition for an electing trust with zero DNI."

inductive Question where
  | grantor (facts : Owner)
  | administration (facts : TrustAdministration)
  deriving Repr, ToJson, FromJson

def run : Question → Outcome Result
  | .grantor x =>
    let p := portion x (credited x.earlyPayment)
    if !ingCovered p then .outside
    else if !figures x then amounts
    else liftAnswer (burden p) (liable x) noBasis
  | .administration f =>
    let (resident,regulation,guidance) := administer f
    .ordinary (.administration resident regulation guidance)

def Law (q : Question) (v : Outcome Result) : Prop :=
  match q with
  | .grantor x =>
    (¬Covered x ∧ v = .outside) ∨ (Covered x ∧
      ((¬figures x ∧ v = amounts) ∨ (figures x ∧ ∃ n, Credited x.earlyPayment n ∧
        liftLaw (Roles (portion x n)) (liable x) noBasis v)))
  | .administration f => ∃ r : Bool,
      (r ↔ f.nongrantor ∧ f.allTaxedDueToFiduciaryOrBeneficiary17742) ∧
      v = .ordinary (.administration r f.necessaryOrAppropriateRegulation f.guidanceForPurposeOf17082)

theorem agrees (q : Question) (v) : run q = v ↔ Law q v := by
  cases q
  case grantor x =>
    have result (p : ING) := lift_agrees (burden p) (Roles p) (liable x) noBasis v (grantor_exception p)
    simp only [Law,← credited_iff,exists_eq_left',← result,run]
    grind [included_portion]
  case administration f =>
    have residence (r : Bool) : (r = true ↔ f.nongrantor = true ∧ f.allTaxedDueToFiduciaryOrBeneficiary17742 = true) ↔
        r = (f.nongrantor && f.allTaxedDueToFiduciaryOrBeneficiary17742) := by
      cases r <;> simp
    simp only [run,Law,administer,residence,exists_eq_left]
    exact eq_comm

def trust (day : Nat) : Question :=
  .grantor ⟨true,false,true,false,true,true,true,100000,80000,
    some ⟨⟨⟨2026,3,day⟩,10000,10000,true,100000,100000,80000,0,0⟩,true,false⟩,
    false,160000,45000⟩

def election : Rule := rule Law run agrees (trust 6)

theorem move_one_day :
    run (trust 6) = .special (.residentTrust true true) ∧
    run (trust 7) = .ordinary (.grantor 160000 45000 true) := by decide +kernel

end TaxLaw.CheckIncompleteGift
