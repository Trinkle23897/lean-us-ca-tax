import TaxLaw.SourceReading
namespace TaxLaw.Withheld
open Lean SourceReading

-- Dollar inputs. Compute in cents internally.
def cents (dollars bp : Nat) := (dollars*bp+50)/100
def saleFraction (dollars : Nat) := (100*dollars+15)/30
structure FamilyPlan where
  firstFamily : Nat
  firstUsed : Nat
  secondFamily : Nat
  secondUsed : Nat
  individualDefinitePlan : Bool
  deriving Repr, ToJson, FromJson
def residence (q : FamilyPlan) :=
  q.individualDefinitePlan && q.firstUsed > 0 && q.secondUsed > 0 &&
    2*q.firstFamily ≥ q.firstUsed && 2*q.secondFamily ≥ q.secondUsed
def defensible (p : FamilyPlan) :=
  p.firstFamily ≤ p.firstUsed && p.secondFamily ≤ p.secondUsed &&
  p.firstUsed ≤ 366 && p.secondUsed ≤ 366
def federalRate (home : Bool) (realized : Nat) :=
  if home && realized ≤ 300000 then 0 else
  if home && realized ≤ 1000000 then 1000 else 1500
structure InterestSale where
  interest897AndTransferorForeign : Bool
  reliable1445bCertificateOrStockExemption : Bool
  maxCertifiedCents : Option Nat
  realizedIncludingLiabilities : Nat
  home : FamilyPlan
  deriving Repr, ToJson, FromJson
def due1445 (p : InterestSale) :=
  if !p.interest897AndTransferorForeign || p.reliable1445bCertificateOrStockExemption then 0
  else
    let g := p.realizedIncludingLiabilities
    let base := cents g (federalRate (residence p.home) g)
    min base (p.maxCertifiedCents.getD base)
def realTransfer : Article "US:1445" :=
  ⟨direct (fun p => defensible p.home) due1445⟩
theorem home_thresholds :
    federalRate true 300000 = 0 ∧ federalRate true 300001 = 1000 ∧
    federalRate true 1000000 = 1000 ∧ federalRate true 1000001 = 1500 ∧
    federalRate false 300000 = 1500 := by decide +kernel
theorem always_capped (p : InterestSale) (n : Nat) (k : p.maxCertifiedCents = some n) :
    due1445 p ≤ n := by simp only [due1445,k,Option.getD]; split <;> omega

inductive Seller where | individual | trust | partnership | corporation | bank | s | financialS
  deriving DecidableEq, Repr, ToJson, FromJson
def gainRate : Seller → Nat
  | .corporation => 884 | .bank => 1084 | .s => 1380 | .financialS => 1580
  | _ => 1230
inductive Choice593 where
  | statutoryThird | formDecimal | alternative (gain : Nat) (certifiedCents : Nat)
  deriving Repr, ToJson, FromJson
structure Property where
  fullPrice : Nat
  californiaInterest : Bool
  transferor : Seller
  organizedQualifiedOrStaffedInCAAfter : Bool
  foreclosureOrBankTrusteeException : Bool
  signedValidSellerExemption : Bool
  notifiedInWriting : Bool
  facilitator : Bool
  method : Choice593
  deriving Repr, ToJson, FromJson
def subject593 (q : Property) :=
  q.californiaInterest && q.fullPrice > 100000 &&
   (q.transferor == .individual || q.transferor == .trust || !q.organizedQualifiedOrStaffedInCAAfter) &&
   !q.foreclosureOrBankTrusteeException && !q.signedValidSellerExemption
def select593 (p : Property) : Option Nat :=
  if !subject593 p then some 0 else
  match p.method with
  | .statutoryThird => some (saleFraction p.fullPrice)
  | .formDecimal => some (cents p.fullPrice 333)
  | .alternative profit certified =>
     if certified ≥ cents profit (gainRate p.transferor) then some certified else none
def saleWithholding : Article "CA:18662" :=
  ⟨direct (fun q : Property => subject593 q && (q.notifiedInWriting || q.facilitator))
     select593⟩
theorem decimal_is_shorter (x : Nat) : cents x 333 ≤ saleFraction x := by
  unfold cents saleFraction; omega
end TaxLaw.Withheld
