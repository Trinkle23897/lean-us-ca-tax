import TaxLaw.RelatedDealOfAPlan
namespace TaxLaw.FiduciaryLaw
open Lean
open TaxExempt (Transaction Record Findings)

/-- A single transaction. Notice of the transaction starts
    the ordinary denial clock. Receipt of notice of *denial*
    is the separate starting point for a restoration claim. -/
structure Notices where
  deal : Transaction
  federalDenialReceived : Option Nat
  stateDenialReceived : Option Nat
  deriving Repr, ToJson, FromJson

def record503 (ca : Bool) (q : Notices) := if ca then q.deal.state else q.deal.irs
def restoration503 (ca : Bool) (q : Notices) :=
   {record503 ca q with noticeTaxYear := if ca then q.stateDenialReceived else q.federalDenialReceived}

def QualifiedClaim (r : Record) (n : Nat) :=
   ∃ a y, r.noticeTaxYear=some a ∧ r.reinstatementClaimYear=some y ∧
          a<y ∧ r.satisfiedNoKnowingRecurrence ∧ n=y+1

theorem claim_after_receipt (r : Record) (n : Nat) :
    TaxExempt.firstReinstated r=some n ↔ QualifiedClaim r n := by
  unfold TaxExempt.firstReinstated QualifiedClaim
  cases r.noticeTaxYear <;> cases r.reinstatementClaimYear <;> simp;grind

def Start503 (t : Transaction) (r : Record) (y : Nat) :=
   (t.substantialAndIntendedToDivert ∧ y=t.taxYearOfDeal) ∨
    (¬t.substantialAndIntendedToDivert ∧ ∃ n, r.noticeTaxYear=some n ∧ y=n+1)

theorem deliberate_diversion (t : Transaction) (r : Record) (y : Nat) :
    TaxExempt.firstDenial t r=some y ↔ Start503 t r y := by
  unfold TaxExempt.firstDenial Start503
  cases t.substantialAndIntendedToDivert <;> cases r.noticeTaxYear <;> simp [eq_comm]

def started503 (ca : Bool) (q : Notices) :=
  TaxExempt.firstDenial q.deal (record503 ca q)
def ends503 (ca : Bool) (q : Notices) :=
  TaxExempt.firstReinstated (restoration503 ca q)

def dates503 (ca : Bool) (q : Notices) :=
  (TaxExempt.examine q.deal).isOk &&
   (restoration503 ca q).noticeTaxYear.all (fun n =>
     n ≥ q.deal.taxYearOfDeal && (q.deal.substantialAndIntendedToDivert ||
               (record503 ca q).noticeTaxYear.any (· ≤ n)))

def denied503 (ca : Bool) (q : Notices) : Option Bool :=
  if !dates503 ca q then none
  else some (prohibited503 ca q.deal && (!ca || q.deal.taxYearOfDeal > 1960) &&
        (started503 ca q).any (· ≤ 2025) && !(ends503 ca q).any (· ≤ 2025))

def StillDenied (ca : Bool) (q : Notices) :=
  prohibited503 ca q.deal ∧ (ca → q.deal.taxYearOfDeal>1960) ∧
  (∃ n, Start503 q.deal (record503 ca q) n ∧ n≤2025) ∧
  ¬∃ m, QualifiedClaim (restoration503 ca q) m ∧ m≤2025

theorem denied_until_restored (ca : Bool) (q : Notices) (v : Bool) :
    denied503 ca q=some v ↔ dates503 ca q ∧ (v ↔ StillDenied ca q) := by
  have passed (k : Option Nat) : k.any (· ≤ 2025) ↔ ∃ n, k=some n ∧ n ≤ 2025 := by
    cases k <;> simp
  simp only [StillDenied,←deliberate_diversion,←claim_after_receipt,←passed]
  cases v <;> simp [denied503,started503,ends503] <;> grind

def pensionNotice (v : Nat) : Notices :=
   ⟨TaxExempt.acquired 25001 true true,some 2023,some v⟩

theorem notice_after_transaction :
    denied503 true (pensionNotice 2023)=some false ∧
    denied503 true (pensionNotice 2024)=some true ∧
    denied503 false (pensionNotice 2024)=some false := by decide +kernel
end TaxLaw.FiduciaryLaw
