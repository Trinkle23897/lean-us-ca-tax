import TaxLaw.DiscountDisposition

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def exchangeDestination : DebtEvent → Option SuccessorDebt
  | .limitedRecognition k _ => some k
  | _ => none
def followsFormerDebt (e : DebtEvent) :=
  (exchangeDestination e).any (fun t => t == .basisFollows || t == .distribution732)

def noDiscount : SecondaryAmounts := ⟨0,0,0,0,0,0,0,0,none,{}⟩
def unpricedDebt : Markets.DiscountBond := ⟨0,none,0,0,false,false,false,false⟩

def marketRecoupRows (x : SecondaryDebt) : TradeRows :=
  let r := priceSecondary x
  let v := r.getD noDiscount
  let b := (secondaryTerms x).getD unpricedDebt
  let ok : Bool := v.marketDiscount>0 && canRecoup x b
  let k := x.event
  let fmv := match k with | .deemedDisposition n => some n | _ => none
  let principal := match k with | .scheduledPrincipal n => some n | _ => none
  let constant := ok && x.constantYield
  let revised := b.revisedWhenOriginalDiscount
  let other := exchangeDestination k
  let exempt := ok && other.isSome
  let transferred := exempt && followsFormerDebt k
  let replacement := exempt && !transferred
  let reset := (x.usedOnPriorPrincipal + if principal.isSome then v.ordinaryNow else 0)
  [[valueIf ok v.ordinaryNow,checkIf r.isNone "Check cumulative discount, assigned basis, proceeds and taxable gain"],
   [valueIf (ok && fmv.isSome) (fmv.getD 0)],
   [valueIf (ok && principal.isSome) v.ordinaryNow],[valueIf (ok && principal.isSome) reset],
   [traceIf ok "Interest except for designated exemption, source-tax and reporting provisions"],
   [valueIf ok v.accrued],[valueIf (ok && !x.amortizingPrincipal && !constant) v.accrued],
   [countIf ok (civilDay x.asOf-civilDay x.acquired)],
   [countIf ok (civilDay x.issue.maturity-civilDay x.acquired)],
   [valueIf constant v.accrued],[dateIf constant x.acquired],[valueIf constant x.purchaseBasis],
   [traceIf (constant && revised.isSome) "Rebase OID obligation"],
   [valueIf (constant && revised.isSome) (revised.getD 0)],
   [traceIf constant "Use prescribed hypothetical §1272 yield"],
   [traceIf constant "Irrevocable per bond"],[valueIf (ok && x.amortizingPrincipal) v.accrued],
   [traceIf exempt "Nonrecognition under coordinating regulations"],
   [valueIf transferred v.unrecoveredAtTransfer],[dateIf transferred x.acquired,valueIf transferred x.purchaseBasis],
   [valueIf transferred v.ordinaryNow,traceIf transferred "Adjust prior OID, market income and gain"],
   [valueIf replacement v.unrecoveredAtTransfer],
   [valueIf (replacement && other == some .exchangedDiscountBond) v.unrecoveredAtTransfer],
   [valueIf (replacement && other == some .exchangedOther) v.unrecoveredAtTransfer,
    traceIf (replacement && other == some .exchangedOther) "Ordinary on later disposition of replacement"],
   [traceIf (other == some .distribution732) "Transferred-basis property"],
   [traceIf ok "Apply regulatory exceptions"],[traceIf exempt "Apply rules similar to §1245(b)"],
   [traceIf (ok && fmv.isSome) "No gift exception to discount recapture"],
   [traceIf exempt "Include qualifying §§354–356 exchanges"],
   [traceIf exempt "Exclude §351 from §1245(b)(3) analogy"],
   [valueIf ok v.ordinaryNow,valueIf (ok && principal.isSome) v.principalLeftInBasis]]

def marketExpenseRows (x : SecondaryDebt) : TradeRows :=
  let result := priceSecondary x
  let v := result.getD noDiscount
  let p := x.borrowing
  let ok := v.timing.isSome
  let r := v.timing.getD ⟨0,0,0,0⟩
  let tax := v.income.interest.toNat
  let net := tax-p.cost
  let release := if p.releaseAgainstNetIncome then min net p.carryIn else 0
  let transfer := ok && (exchangeDestination x.event).isSome
  let sold := ok && (match x.event with | .sale _ => true | _ => false)
  let held := transfer && followsFormerDebt x.event
  [[valueIf ok r.deferredNow,valueIf ok r.availableNow,checkIf result.isNone "Reconcile net expense and bond status"],
   [traceIf (ok && release>0) "Release against current net interest"],[valueIf ok net],
   [traceIf (ok && p.releaseAgainstNetIncome) "Election made for this bond"],[valueIf ok release],
   [valueIf ok p.carryIn],[traceIf ok "Opening disallowed amount"],[traceIf ok "Exclude prior releases"],
   [valueIf ok net],[valueIf sold (r.drawn-release)],
   [traceIf transfer "Release restricted on nonrecognition"],[valueIf transfer (r.drawn-release)],
   [valueIf transfer r.remainder],[valueIf held r.remainder],
   [valueIf (transfer && !held) r.remainder],[valueIf ok (r.drawn-release)],
   [valueIf ok (p.carryIn+r.deferredNow)],[valueIf ok (p.cost-tax)],
   [valueIf ok p.cost],[valueIf ok tax],
   [traceIf (ok && p.bank) "Bank allocation under §291(e)",traceIf ok "Include attributable short sale costs"]]

def marketTermsForDiscount (x : SecondaryDebt) : TradeRows :=
  let result := priceSecondary x
  let r := result.getD noDiscount
  let ok := result.isSome
  let b := (secondaryTerms x).getD unpricedDebt
  let price := ((discountAtIssue x.issue).map (·.allocated)).getD 0
  let covered := ok && r.marketDiscount>0
  let adjusted := b.revisedWhenOriginalDiscount.isSome
  let usual := b.revisedWhenOriginalDiscount.getD b.redemption
  let purchase := x.originalDiscountPurchase1012 && x.purchaseBasis<price
  let elected := covered && b.currentInclusionElection
  [[traceIf ok "Market discount status",checkIf (!ok) "Verify purchase and discount records"],
   [valueIf covered r.marketDiscount],[traceIf b.shortSavingsOr453B "Excluded class"],
   [traceIf (!Markets.laterYear x.issue.issuance x.issue.maturity) "Short-term fixed maturity"],
   [traceIf x.savingsBond "United States savings bond"],[traceIf x.installment453B "Section 453B obligation"],
   [traceIf (ok && b.taxExempt) "Exclude from §1277 only"],
   [traceIf (ok && b.originalIssueWithoutException) "Acquired at issue"],
   [traceIf purchase "Discounted purchase exception"],
   [traceIf x.originalDiscountPurchase1012 "Cost basis under §1012"],
   [valueIf purchase (price-x.purchaseBasis)],
   [traceIf x.reorganizationForMarketDiscount "Reorganization exchange for market discount debt",
    traceIf x.oldSameTermAndYield "Same term and rate predecessor issued by July 18, 1984: §1276 exception only"],
   [traceIf x.originalOrCarryoverFromOriginal "Include holder deriving basis from original purchaser"],
   [valueIf ok (usual-x.purchaseBasis)],[valueIf ok b.redemption],[valueIf ok x.purchaseBasis],
   [valueIf (ok && adjusted) usual],[ratioIf ok (b.redemption*b.completeYearsRemaining) 400],
   [traceIf ok "Evidence of indebtedness"],[valueIf (ok && adjusted) usual],
   [valueIf (ok && adjusted) price],[valueIf (ok && adjusted) x.priorGrossOIDAtPurchase],
   [traceIf ok "Use original pricing definitions"],
   [traceIf elected "Current inclusion election"],[traceIf elected "Exclude §§1276 and 1277"],
   [valueIf elected r.annualElection],[traceIf elected "Interest subject to express statutory exceptions"],
   [dateIf elected (x.election.getD x.acquired)],[traceIf elected "All later acquisitions until authorized revocation"],
   [valueIf elected r.adjustedAtEvent],[checkIf x.amortizingPrincipal "Check adjustments for multiple principal receipts"]]

inductive BondDiscountCases where
  | dailyOID (facts : CouponYield)
  | discountRecovery (facts : SecondaryDebt)
  | deferredExpense (facts : SecondaryDebt)
  | marketBond (facts : SecondaryDebt)
  | exemptOriginal (facts : CouponYield)
  deriving Repr, ToJson, FromJson

def bondDiscountPlan : BondDiscountCases → Plan TradeEffect
  | .dailyOID x => ⟨"US:1272",originalYieldRows x⟩
  | .discountRecovery x => ⟨"US:1276",marketRecoupRows x⟩
  | .deferredExpense x => ⟨"US:1277",marketExpenseRows x⟩
  | .marketBond x => ⟨"US:1278",marketTermsForDiscount x⟩
  | .exemptOriginal x => ⟨"US:1288",exemptAccrualRows x⟩

abbrev bondDiscountRule := readPlan bondDiscountPlan
theorem bondDiscount_cases (k : String) (x : BondDiscountCases) (v : Judgments TradeEffect) :
    resolve (bondDiscountRule k) x = some v ↔ permits (bondDiscountRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
