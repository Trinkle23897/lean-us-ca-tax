import TaxLaw.CheckCorporateAssessment

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

/-- One fuel purchase. Separate liabilities so a payment can be
  reconciled against a common underlying tax without double-counting it. -/
structure ExciseClaim where
  taxedBy4081or4091 : Bool
  certifiedEntitlementFor6011or6012 : Bool
  boardFormProvided : Bool
  acceptedInGoodFaith : Bool
  eligibleUse : Bool
  receivedRefundOrIncomeTaxCredit : Bool
  taxOnExciseCents : Nat
  taxOnExciseRemittedBySeller : Nat
  dueWithoutCertificationCents : Nat
  knewAtPurchaseOfIneligibility : Bool
  personalGainOrTaxEvasion : Bool
  purposeToEvadePaymentOfApplicableTaxToSeller : Bool
  deriving Repr, ToJson, FromJson

structure ExciseConsequences where
  prescribedFormRequired : Bool
  sellerRelieved : Bool
  purchaserTaxOnUnremittedExcise : Nat
  knowingCertifierTax : Nat
  additionalPenaltyInTenthsOfCent : Nat
  misdemeanor7153 : Bool
  deriving Repr, ToJson, DecidableEq

def declarationCharge (x : ExciseClaim) : ExciseConsequences :=
  let disallowed := !x.eligibleUse || !x.receivedRefundOrIncomeTaxCredit
  let intentional := x.knewAtPurchaseOfIneligibility
  let evadesSeller := x.purposeToEvadePaymentOfApplicableTaxToSeller
  ⟨true, x.boardFormProvided && x.acceptedInGoodFaith,
    if x.boardFormProvided && disallowed then x.taxOnExciseCents - x.taxOnExciseRemittedBySeller else 0,
    if intentional then x.dueWithoutCertificationCents else 0,
    if intentional && (x.personalGainOrTaxEvasion || evadesSeller) then max 500000 x.dueWithoutCertificationCents else 0,
    intentional && evadesSeller⟩

def DeclarationDebts (x : ExciseClaim) (r : ExciseConsequences) :=
  r.prescribedFormRequired ∧ (r.sellerRelieved ↔ x.acceptedInGoodFaith ∧ x.boardFormProvided) ∧
  r.purchaserTaxOnUnremittedExcise =
    (if (x.eligibleUse ∧ x.receivedRefundOrIncomeTaxCredit) ∨ ¬x.boardFormProvided
     then 0 else x.taxOnExciseCents - min x.taxOnExciseRemittedBySeller x.taxOnExciseCents) ∧
  (r.misdemeanor7153 ↔ x.purposeToEvadePaymentOfApplicableTaxToSeller ∧ x.knewAtPurchaseOfIneligibility) ∧
  r.knowingCertifierTax = (if x.knewAtPurchaseOfIneligibility then x.dueWithoutCertificationCents else 0) ∧
  r.additionalPenaltyInTenthsOfCent = (if r.misdemeanor7153 ∨ (x.knewAtPurchaseOfIneligibility ∧ x.personalGainOrTaxEvasion)
    then max r.knowingCertifierTax (500 * 100 * 10) else 0)

theorem separate_liabilities (x : ExciseClaim) (r : ExciseConsequences) :
    declarationCharge x = r ↔ DeclarationDebts x r := by
  cases r
  simp [declarationCharge, DeclarationDebts, Nat.max_comm]
  grind (splits := 32)

def exciseLiabilities (x : ExciseClaim) :=
  assess (x.certifiedEntitlementFor6011or6012 && x.taxedBy4081or4091)
    x.knewAtPurchaseOfIneligibility (declarationCharge x)

def ExciseTaxAndPenalties (x : ExciseClaim) (y : Outcome ExciseConsequences) :=
  Determination (x.taxedBy4081or4091 ∧ x.certifiedEntitlementFor6011or6012)
    x.knewAtPurchaseOfIneligibility (DeclarationDebts x) y

theorem fuel_certification (x : ExciseClaim) (y : Outcome ExciseConsequences) :
    exciseLiabilities x = y ↔ ExciseTaxAndPenalties x y := by
  apply determines _ Iff.rfl (separate_liabilities x) y
  simp [and_comm]

def fuelAttestation := rule ExciseTaxAndPenalties exciseLiabilities fuel_certification
  ⟨true,true,true,true,false,false,65000,15000,65000,true,true,false⟩
end TaxLaw.CheckCorporate
