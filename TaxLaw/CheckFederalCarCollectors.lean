import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalCarBalance

namespace TaxLaw.CheckFederalCarCollectors
open Lean StatutoryCheck

open CheckFederalCarSecurity CheckFederalCarBalance
open CheckFederalEnergyCosts (cents)
open California (Date)

inductive Collector where
  | directly
  | agent (hasInformation principalIsIndividual principalReceivesInBusiness : Bool)
  | principal (agentInBusiness agentHasInformation : Bool)
  deriving Repr, ToJson, FromJson

def reporter : Collector → Bool
  | .directly => true
  | .agent info individual business => info || (individual && !business)
  | .principal business info => !business || !info

theorem single_reporter (i a b : Bool) :
    (reporter (.agent i a b) = true) ↔
      ¬((a = false ∨ b) ∧ reporter (.principal true i) = true) := by
  cases i <;> cases a <;> cases b <;> decide

inductive Location where
  | usPerson | foreignReceivingInUS | cfc | abroad (gross connected : Nat)
  deriving Repr, ToJson, FromJson

def jurisdiction : Location → Bool
  | .abroad gross connected => gross > 0 && gross ≤ 2*connected
  | _ => true

structure Payor where
  recordBorrower : Borrower
  foreignNraEstateOrTrust : Bool
  actsInUSTransferToUSOrUSMail : Bool
  validAndReliableW8 : Bool
  evidence16049_5c : Bool
  deriving Repr, ToJson, FromJson

def exempt (p : Payor) :=
  p.recordBorrower == .other || (p.foreignNraEstateOrTrust &&
    (if p.actsInUSTransferToUSOrUSMail then p.validAndReliableW8 else p.evidence16049_5c))

structure InterestReceipt where
  received : Date
  lastAccrual : Date
  interestCents : Nat
  accruedByEndOf2025Cents : Nat
  useJan15Option : Bool
  deriving Repr, ToJson, FromJson

def InterestReceipt.valid (i : InterestReceipt) (start : Date) :=
  i.received.valid && i.lastAccrual.valid && start.stamp ≤ i.received.stamp &&
    i.accruedByEndOf2025Cents ≤ i.interestCents

def attributed (i : InterestReceipt) :=
  if i.received.year != 2025 then 0
  else if i.lastAccrual.year ≤ 2025 || (i.useJan15Option && i.lastAccrual.stamp ≤ 20260115)
       then i.interestCents else i.accruedByEndOf2025Cents

def received2025 (i : InterestReceipt) :=
  if i.received.year = 2025 then
    if 2025 < i.lastAccrual.year ∧ (i.useJan15Option = false ∨ i.lastAccrual.stamp > 20260115)
      then i.accruedByEndOf2025Cents else i.interestCents
  else 0

theorem attribution (i : InterestReceipt) : attributed i = received2025 i := by
  unfold attributed received2025
  grind

def january : InterestReceipt := ⟨⟨2025,12,31⟩,⟨2026,1,15⟩,72000,36000,true⟩

theorem jan16_requires_whole_period_split :
    attributed january = 72000 ∧
    attributed {january with lastAccrual := ⟨2026,1,16⟩} = 36000 ∧
    attributed {january with useJan15Option := false} = 36000 := by decide +kernel

-- One period per unchanged collector, documentation and security.
-- The caller combines all periods of ONE recipient and ONE loan.
structure Period where
  receivingInOrdinaryBusinessOrHoldingBusinessLoan : Bool
  collector : Collector
  whereReceived : Location
  borrower : Payor
  security : Collateral
  receipts : List InterestReceipt
  deriving Repr, ToJson, FromJson

def inScope (q : Period) :=
  q.receivingInOrdinaryBusinessOrHoldingBusinessLoan && reporter q.collector &&
    jurisdiction q.whereReceived && !(exempt q.borrower)

def applies (q : Period) : Prop :=
  q.receivingInOrdinaryBusinessOrHoldingBusinessLoan ∧
  (match q.collector with
    | .directly => True
    | .agent info individual business => ¬(info = false ∧ (individual = false ∨ business))
    | .principal business info => ¬(business ∧ info)) ∧
  (match q.whereReceived with
    | .abroad gross connected => connected ≥ (gross+1)/2 ∧ 0 < gross
    | _ => True) ∧
  q.borrower.recordBorrower ≠ .other ∧ ¬(q.borrower.foreignNraEstateOrTrust ∧
    ((q.borrower.actsInUSTransferToUSOrUSMail ∧ q.borrower.validAndReliableW8) ∨
    (q.borrower.actsInUSTransferToUSOrUSMail = false ∧ q.borrower.evidence16049_5c)))

theorem location_and_agent (p : Period) : inScope p = true ↔ applies p := by
  unfold inScope applies exempt
  cases p.collector <;> cases p.whereReceived <;>
    simp [reporter,jurisdiction] <;> grind

def total (x : Loan) (q : Period) :=
  if inScope q then
    portion {x with collateralDuringInterestPeriod := q.security} *
      cents ((q.receipts.map attributed).sum)
  else 0

noncomputable def reported (x : Loan) (q : Period) : Rat := by
  classical
  exact if applies q then cents ((q.receipts.map received2025).sum) *
    specified {x with collateralDuringInterestPeriod := q.security} else 0

theorem per_receipt (x : Loan) (q : Period) : total x q = reported x q := by
  have h := location_and_agent q
  have ha := funext attribution
  simp only [total,reported,ha,allocated]
  grind

def domestic : Period :=
  ⟨true,.principal true false,.usPerson,⟨.individual,false,true,false,false⟩,
    .initial .firstVoluntary,[january]⟩

theorem exceptions_are_local :
    total current domestic = 60000 ∧ total current {domestic with collector := .principal true true} = 0 ∧
    total current {domestic with whereReceived := .abroad 101 50} = 0 ∧
    total current {domestic with whereReceived := .abroad 100 50} = 60000 ∧
    total current {domestic with borrower := ⟨.individual,true,true,false,true⟩} = 60000 ∧
    total current {domestic with borrower := ⟨.individual,true,true,true,false⟩} = 0 := by decide +kernel

end TaxLaw.CheckFederalCarCollectors
