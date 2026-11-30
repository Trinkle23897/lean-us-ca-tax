import TaxLaw.RegionalAgencyRights
import TaxLaw.DistrictRestitution
import TaxLaw.OverpaymentInterestPeriods
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive LevyFinding where
  | noInvalidity | invalidOnOtherGrounds | unconstitutional | articleXIIIA4
  deriving Repr, ToJson, FromJson, DecidableEq
structure ChallengedLevy where
  underPart16 : Bool
  countyLevyInConformity : Bool
  competentCourt : Bool
  basis : LevyFinding
  finalNonappealableOn : Option Date
  depositedAndHeldByBoardOn : Option Date
  deriving Repr, ToJson, FromJson
def invalidDistrictTax (t : ChallengedLevy) :=
  t.underPart16 && t.competentCourt && t.basis != .noInvalidity &&
    t.finalNonappealableOn.any Date.valid
def unconstitutionalCountyTax (t : ChallengedLevy) :=
  invalidDistrictTax t && t.countyLevyInConformity &&
    (t.basis == .unconstitutional || t.basis == .articleXIIIA4)
def chapterFourAccount (t : ChallengedLevy) :=
  unconstitutionalCountyTax t && t.depositedAndHeldByBoardOn.any Date.valid
def firstImpoundActDay : Date := ⟨1993,10,11⟩
def chapterFourWindow (t : ChallengedLevy) : Local.CreditClaim :=
  ⟨t.finalNonappealableOn.getD firstImpoundActDay,t.depositedAndHeldByBoardOn.any Date.valid,
    false,0,false,firstImpoundActDay⟩
def canSueAfterSilence (t : ChallengedLevy) :=
  Procedure.months (Local.qNext (Local.lastFile (chapterFourWindow t))) 6

structure InvalidPurchase where
  purchasedTPPSubjectToLevy : Bool
  purchasedAsRetailer : Bool
  reimbursedRetailerOrPaid : Bool
  receiptOrOtherPaymentProof : Bool
  dateOfPurchase : Option Date
  placeDocumented : Bool
  propertyDescribed : Bool
  priceShownCents : Option Nat
  statedTaxCents : Option Nat
  rateShownPPM : Option Nat
  selfReportedUse : Bool
  selfReportedPaymentCents : Option Nat
  remittancePeriodIdentified : Bool
  deriving Repr, ToJson, FromJson
def eligiblePurchaser (p : InvalidPurchase) :=
  p.purchasedTPPSubjectToLevy && !p.purchasedAsRetailer && p.reimbursedRetailerOrPaid
def documentedInvalidTax (p : InvalidPurchase) : Option Nat :=
  p.statedTaxCents <|> (p.priceShownCents.bind fun price =>
    p.rateShownPPM.map fun ppm => (price*ppm+500000)/1000000)
def paidSelfReportedTax (p : InvalidPurchase) :=
  p.selfReportedPaymentCents.isSome && p.selfReportedPaymentCents == documentedInvalidTax p &&
    p.remittancePeriodIdentified
def originalPurchaseProof (p : InvalidPurchase) (filing : Date) :=
  p.receiptOrOtherPaymentProof && p.dateOfPurchase.any (fun d => d.valid && civilDay d ≤ civilDay filing) &&
    p.placeDocumented && p.propertyDescribed && p.priceShownCents.isSome &&
    (documentedInvalidTax p).isSome && (!p.selfReportedUse || paidSelfReportedTax p)
structure ImpoundClaim where
  levy : ChallengedLevy
  written : Bool
  specificGrounds : Bool
  purchases : List InvalidPurchase
  filedOn : Date
  overpayments : Option (List InterestOnExcess)
  deriving Repr, ToJson, FromJson
def claimantDocuments (q : ImpoundClaim) : Local.CreditClaim :=
  {chapterFourWindow q.levy with
    qualifyingBuyerPaidOrReimbursed := !q.purchases.isEmpty && q.purchases.all eligiblePurchaser
    aggregatePurchaseCents := (q.purchases.filterMap (·.priceShownCents)).sum
    writtenGroundAndAllRequiredProofIncludingUsePeriods := q.written && q.specificGrounds &&
      q.purchases.all (fun p => originalPurchaseProof p q.filedOn)
    filed := q.filedOn}
def article13Claim (q : ImpoundClaim) :=
  invalidDistrictTax q.levy && q.levy.basis == .articleXIIIA4 &&
    q.levy.depositedAndHeldByBoardOn.any Date.valid
def invalidTaxRefundDue (q : ImpoundClaim) :=
  article13Claim q && q.filedOn.valid && Local.isClaim (claimantDocuments q)
def documentedLevyCents (q : ImpoundClaim) := (q.purchases.filterMap documentedInvalidTax).sum
def claimInterestOnLevy (q : ImpoundClaim) : Option Nat := do
  let tranches ← q.overpayments
  guard ((tranches.map InterestOnExcess.overpaidCents).sum == documentedLevyCents q)
  guard (tranches.all fun t => t.overpaidOn.valid && civilDay t.overpaidOn ≤ civilDay q.filedOn &&
    match t.settlement with
    | .refund _ _ filed _ => filed == some q.filedOn
    | .credit _ => false)
  let accrued ← tranches.mapM (fun t => excessivePaymentInterest "6907" t)
  return accrued.sum + (tranches.map (restoredInterest "6907")).sum
def invalidPurchaseRows (key : String) (q : ImpoundClaim) : Plan RegionalEffect :=
  let w := claimantDocuments q
  let qualified := article13Claim q && w.qualifyingBuyerPaidOrReimbursed
  let tested (p : InvalidPurchase → Bool) := qualified && q.purchases.all p
  let approved := invalidTaxRefundDue q
  let interest := claimInterestOnLevy q
  ⟨key,[
    [clause qualified False (.instruction "Purchaser may claim refund from the Board under Article XIII A, §4."),
     clause approved False (.cents (documentedLevyCents q)),
     clause approved False (.instruction "Statutory requirements met, subject to the chapter's impounded-fund limits.")],
    regionalRow (qualified && w.writtenGroundAndAllRequiredProofIncludingUsePeriods)
      "Written claim specifies grounds and includes payment proof, such as invoices, sales bills or contracts.",
    regionalRow (tested fun p => p.dateOfPurchase.any Date.valid && p.placeDocumented)
      "Purchase dates and places documented.",
    regionalRow (tested (·.propertyDescribed)) "Purchased property described.",
    regionalAmount (tested (fun p => p.priceShownCents.isSome)) w.aggregatePurchaseCents,
    regionalAmount (tested (fun p => (documentedInvalidTax p).isSome)) (documentedLevyCents q),
    regionalRow (qualified && q.purchases.any (·.selfReportedUse) &&
      q.purchases.all (fun p => !p.selfReportedUse || paidSelfReportedTax p))
      "Claim also identifies self-reported use tax paid and remittance period.",
    regionalRow (qualified && w.aggregatePurchaseCents ≥ 500000)
      "Single or aggregate purchases meet the $5,000 minimum.",
    [clause (article13Claim q) False (.begins (Local.openClaims w)),
     clause (article13Claim q) False (.deadline (Local.lastFile w))],
    regionalRow qualified "Purchaser bought property subject to the unconstitutional tax outside retailer capacity.",
    [clause approved False (.instruction "Allow §6907 interest."),
     clause (approved && interest.isSome) False (.cents (interest.getD 0)),
     clause (approved && interest.isNone) False (.review "Reconcile payment tranches and §6907 interest periods and rates.")]]⟩

def unconstitutionalExample : ChallengedLevy :=
  ⟨true,true,true,.articleXIIIA4,some ⟨2024,12,5⟩,some ⟨2024,12,16⟩⟩
def documentedPurchase (price : Nat) : InvalidPurchase :=
  ⟨true,false,true,true,some ⟨2024,11,15⟩,true,true,some price,none,some 7500,false,none,false⟩
def purchaseClaim : ImpoundClaim :=
  ⟨unconstitutionalExample,true,true,[documentedPurchase 250000,documentedPurchase 250000],
    ⟨2025,12,31⟩,none⟩
theorem invalid_levy_purchase_floor (q : ImpoundClaim)
    (h : (claimantDocuments q).aggregatePurchaseCents < 500000) :
    invalidTaxRefundDue q = false := by simp [invalidTaxRefundDue,Local.below_floor _ h]
theorem aggregate_purchases_and_suit :
    invalidTaxRefundDue purchaseClaim ∧ documentedLevyCents purchaseClaim = 3750 ∧
    ¬invalidTaxRefundDue {purchaseClaim with purchases := [documentedPurchase 499999]} ∧
    ¬invalidTaxRefundDue {purchaseClaim with filedOn := ⟨2026,1,1⟩} ∧
    canSueAfterSilence unconstitutionalExample = ⟨2026,7,1⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
