import TaxLaw.YearsOfDeathRelief
namespace TaxLaw.FiduciaryLaw
open Lean
open California (Date)
open TrustIncome (Relief extra)

/-- The §692(d)(3) amount is tax recomputed on the reserved
    items only. Supply its amount for this jurisdiction and the
    sum of (d)(1) forgiveness in all other eligible years. -/
structure DeathTax where
  when : ReliefYear
  taxWithinScope : Nat
  stillUnpaidAtDeathIncludingAdditions : Nat
  deferredPayNormallyPayableAfterDeath : Bool
  butForActionOn : Option Date
  reservedOnlyTax : Nat
  otherYearsForgivenUnderD1 : Nat
  deriving Repr, ToJson, FromJson

def cutoff692 (q : DeathTax) :=
  match q.when.route with
  | .astronaut _ => q.when.death.stamp
  | _ => 20010911

def reserveApplies (q : DeathTax) :=
  q.deferredPayNormallyPayableAfterDeath ||
      q.butForActionOn.any (fun d => d.stamp > cutoff692 q)

def canCompute (q : DeathTax) :=
  q.butForActionOn.all Date.valid && q.reservedOnlyTax ≤ q.taxWithinScope &&
  (reserveApplies q || q.reservedOnlyTax == 0)

structure Forgiveness where
  taxNotImposed : Nat
  cannotAssessAbateOrRefund : Nat
  deemedPayment : Nat
  deriving DecidableEq, Repr, ToJson

def finalClaim (q : DeathTax) : Relief :=
  { person := .specified q.when.startYear, year := q.when.year,
    deathYear := q.when.deathYear, ineligiblePriorTaxStillUnpaid := 0,
    totalForgivenToSpecified := q.otherYearsForgivenUnderD1+(q.taxWithinScope-q.reservedOnlyTax) }

def reliefAmount (ca : Bool) (q : DeathTax) : Option Forgiveness :=
  match years692 q.when with
  | none => none
  | some .outside => some ⟨0,0,0⟩
  | some .subtitleA => some ⟨q.taxWithinScope,0,0⟩
  | some .unpaidBeforeService => some ⟨0,q.stillUnpaidAtDeathIncludingAdditions,0⟩
  | some .chapter1ExceptReserved =>
     if !canCompute q then none
     else some ⟨q.taxWithinScope-q.reservedOnlyTax,0,if ca then 0 else extra (finalClaim q)⟩

def AmountRelieved (ca : Bool) (q : DeathTax) (v : Forgiveness) : ReliefScope → Prop
  | .outside => v=⟨0,0,0⟩
  | .subtitleA => v=⟨q.taxWithinScope,0,0⟩
  | .unpaidBeforeService => v=⟨0,q.stillUnpaidAtDeathIncludingAdditions,0⟩
  | .chapter1ExceptReserved =>
    canCompute q ∧ v.taxNotImposed+q.reservedOnlyTax=q.taxWithinScope ∧
    v.cannotAssessAbateOrRefund=0 ∧
    ((ca ∨ q.when.year≠q.when.deathYear) → v.deemedPayment=0) ∧
    (¬ca ∧ q.when.year=q.when.deathYear →
      v.deemedPayment+v.taxNotImposed+q.otherYearsForgivenUnderD1 =
        max 10000 (v.taxNotImposed+q.otherYearsForgivenUnderD1))

theorem payment_only_in_last_year (ca : Bool) (x : DeathTax) (v : Forgiveness) :
    reliefAmount ca x=some v ↔
      ∃ s, years692 x.when=some s ∧ AmountRelieved ca x v s := by
  cases k : years692 x.when with
  | none => simp [reliefAmount,k]
  | some s =>
    have h : canCompute x → x.reservedOnlyTax≤x.taxWithinScope := by simp [canCompute];grind
    cases v
    cases s <;> simp [reliefAmount,k,AmountRelieved,extra,finalClaim] <;> grind

def decedent : DeathTax :=
  ⟨⟨.astronaut true,2025,⟨2025,9,2⟩,false,none,false,none,2025⟩,
      8000,0,true,none,3300,2300⟩

theorem final_payment_differs :
    reliefAmount false decedent=some ⟨4700,0,3000⟩ ∧
    reliefAmount true decedent=some ⟨4700,0,0⟩ := by decide +kernel
end TaxLaw.FiduciaryLaw
