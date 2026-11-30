import TaxLaw.DebtIssuePrices

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open Markets (Accrual)

deriving instance Repr, ToJson, FromJson for Markets.PrivateLoan

inductive PrepaymentRisk where
  | remicOrMortgage | collateral | pool | permittedRetailPool
  deriving Repr, DecidableEq, ToJson, FromJson

structure PrepaymentValue where
  kind : PrepaymentRisk
  endingPresentValue : Nat
  redemptionPayments : Nat
  deriving Repr, ToJson, FromJson

structure InterestPeriod where
  terms : Accrual
  accelerated : Option PrepaymentValue := none
  deriving Repr, ToJson, FromJson

/-- Normalized yield, current events and the prescribed prepayment
    assumption are fixed inputs. Preserve each daily portion as an
    exact rational. Round only the annual sum per instrument. -/
def grossPeriodOID (p : InterestPeriod) : Nat × Nat :=
  let a := p.terms
  match p.accelerated.filter (·.kind != .permittedRetailPool) with
  | none =>
    (a.adjustedIssueAtPeriodStart*a.normalizedPeriodYieldNumerator-a.periodInterest*a.yieldDenominator,
     a.yieldDenominator)
  | some q => (q.endingPresentValue+q.redemptionPayments-a.adjustedIssueAtPeriodStart,1)

def heldOIDPortion (p : InterestPeriod) (reduced : Bool) : Nat × Nat :=
  let (n,d) := grossPeriodOID p
  let a := p.terms
  let intervals := d*a.periodDays
  let remaining := a.remainingGrossOIDAtAcquisition
  if reduced && a.premiumAtAcquisition > 0 then
    (n*a.daysOwned*(remaining-a.premiumAtAcquisition),intervals*remaining)
  else (n*a.daysOwned,intervals)

def aggregateFractions (amounts : List (Nat × Nat)) :=
  let part := amounts.foldl (fun (t : Nat × Nat) (a : Nat × Nat) =>
    (t.1*a.2+a.1*t.2,t.2*a.2)) (0,1)
  (part.1+part.2/2)/part.2

structure CouponYield where
  debt : PricedIssue
  periods : List InterestPeriod
  savingsBond : Bool := false
  personalLoan : Option Markets.PrivateLoan := none
  life811b : Bool := false
  bought : Bool
  basisFromPredecessor : Bool := false
  pricePaid : Nat
  adjustedIssueWhenBought : Nat
  redemptionRemainingWhenBought : Nat
  basisBeforeNewOID : Nat
  scheduleAndAdjustmentsVerified : Bool
  deriving Repr, ToJson, FromJson

def exemptOID (x : CouponYield) := x.debt.exempt103 || x.debt.exemptRegardlessOfHolder
def boughtByPurchase (x : CouponYield) := x.bought && !x.basisFromPredecessor
def aboveParAtPurchase (x : CouponYield) := boughtByPurchase x && x.pricePaid > x.redemptionRemainingWhenBought
def shortYield (x : CouponYield) := !Markets.laterYear x.debt.issuance x.debt.maturity

def omitAnnualDiscount (x : CouponYield) :=
  exemptOID x || shortYield x || x.savingsBond || x.personalLoan.any Markets.smallPersonal ||
    x.life811b || aboveParAtPurchase x

structure AnnualDiscountAmounts where
  totalOID : Nat
  gross : Nat
  holder : Nat
  taxable : Nat
  taxExemptBasis : Nat
  basisAfter : Nat
  deriving Repr, DecidableEq, ToJson

def calculateAnnualOID (x : CouponYield) : Option AnnualDiscountAmounts := do
  let issued ← discountAtIssue x.debt
  guard (x.scheduleAndAdjustmentsVerified && !x.periods.isEmpty &&
    x.periods.all (fun p => Markets.validAccrual p.terms))
  let exemption := exemptOID x
  let amount := if exemption then issued.nominal else issued.original
  let remaining := x.redemptionRemainingWhenBought-x.adjustedIssueWhenBought
  let premium := if boughtByPurchase x then min remaining (x.pricePaid-x.adjustedIssueWhenBought) else 0
  guard (x.periods.all (fun p => p.terms.premiumAtAcquisition == premium &&
    (premium == 0 || p.terms.remainingGrossOIDAtAcquisition == remaining)))
  let annual := fun adjusted => aggregateFractions (x.periods.map (fun s => heldOIDPortion s adjusted))
  let gross := if amount>0 then annual false else 0
  let holder := if amount>0 && !aboveParAtPurchase x then annual true else 0
  let duplicate := (x.periods.map (·.terms.alreadyIncludibleForTheseDays)).sum
  guard (gross ≤ amount && duplicate ≤ holder)
  let included := if omitAnnualDiscount x then 0 else holder-duplicate
  let basis := if exemption then holder-duplicate else 0
  return ⟨amount,gross,holder,included,basis,x.basisBeforeNewOID+included+basis⟩

def accrualPeriods (x : CouponYield) : TradeRows :=
  let q := x.periods
  let p := q.filter (fun s => s.accelerated.any (·.kind != .permittedRetailPool))
  let pre := !p.isEmpty
  let regular := q.filter (fun s => !s.accelerated.any (·.kind != .permittedRetailPool))
  let active := !regular.isEmpty
  let has := fun k => q.any (fun i => i.accelerated.any (·.kind == k))
  let price := ((discountAtIssue x.debt).map (·.allocated)).getD 0
  let parts := fun (periods : List InterestPeriod) => aggregateFractions (periods.map (fun s => heldOIDPortion s false))
  [[valueIf active (parts regular)],
   [traceIf active "Price times period yield before payable interest"],
   [traceIf active "Opening adjusted issue price"] ++ regular.map (fun s => valueIf active s.terms.adjustedIssueAtPeriodStart),
   [traceIf active "Yield adjusted to period"] ++ regular.map (fun s =>
     ratioIf active s.terms.normalizedPeriodYieldNumerator s.terms.yieldDenominator),
   [valueIf active (regular.map (·.terms.periodInterest)).sum],
   [traceIf active "Adjusted issue price"],[valueIf active price],
   [traceIf active "Prior adjustments"] ++ regular.map (fun s => valueIf active ((s.terms.adjustedIssueAtPeriodStart:Int)-price)),
   [countIf active regular.length,traceIf active "Maturity-aligned six-month periods unless regulations allow another convention"],
   [valueIf pre (parts p)],[traceIf pre "Use ending present value plus redemption payments"],
   [traceIf pre "Less beginning adjusted issue price"],[traceIf pre "Compute remaining-payment present value"],
   [traceIf pre "Original normalized yield"],[traceIf pre "Use events through period end"],
   [traceIf pre "Prescribed prepayment assumption"],[countIf pre p.length],
   [traceIf (has .remicOrMortgage) "Regular REMIC interest or qualified mortgage"],
   [traceIf (has .collateral) "Collateral prepayments or prescribed acceleration"],
   [traceIf (has .pool) "Prepayment-sensitive pool"],[traceIf (has .permittedRetailPool) "Regulatory retail exception"]]

def originalYieldRows (x : CouponYield) : TradeRows :=
  let priced := calculateAnnualOID x
  let ok := priced.isSome
  let v := priced.getD ⟨0,0,0,0,0,0⟩
  let loan := x.personalLoan.getD ⟨false,0,0,false⟩
  let valid := x.personalLoan.isSome && Markets.smallPersonal loan
  let extra := x.pricePaid-x.adjustedIssueWhenBought
  let remaining := x.redemptionRemainingWhenBought-x.adjustedIssueWhenBought
  let acquired := ok && boughtByPurchase x && !aboveParAtPurchase x
  [[valueIf ok v.taxable,checkIf (!ok) "Verify discount, period prices, daily accruals and prior inclusions"],
   [traceIf (omitAnnualDiscount x) "Current holder inclusion exception"],
   [traceIf (exemptOID x) "Tax-exempt"],[traceIf x.savingsBond "US savings bond"],
   [traceIf (shortYield x) "Matures within a year of issue"],[traceIf valid "Private-loan exception"],
   [traceIf loan.naturalToNaturalOutsideBusiness "Natural-person nonbusiness loan"],
   [valueIf valid (loan.loanAndOutstandingPrior+loan.relevantSpousalLoansAfterSeparateLivingTests)],
   [traceIf loan.principalAvoidancePurpose "Principal avoidance purpose defeats exception"],
   [valueIf x.personalLoan.isSome loan.relevantSpousalLoansAfterSeparateLivingTests]] ++ accrualPeriods x ++
  [[valueIf acquired (v.gross-v.holder)],[ratioIf acquired extra remaining],[valueIf acquired extra],
   [valueIf acquired x.pricePaid],[valueIf acquired x.adjustedIssueWhenBought],[valueIf acquired remaining],
   [traceIf (aboveParAtPurchase x || x.life811b) "Holder outside §1272"],
   [traceIf (aboveParAtPurchase x) "Premium above remaining redemption"],[traceIf x.life811b "§811(b) insurer"],
   [traceIf acquired "Purchase"],[traceIf x.bought "Acquired instrument"],
   [traceIf (boughtByPurchase x) "Independent cost basis"],[valueIf ok v.taxable,valueIf ok v.basisAfter]]

def exemptAccrualRows (x : CouponYield) : TradeRows :=
  let r := calculateAnnualOID x
  let d := r.getD ⟨0,0,0,0,0,0⟩
  let ok := exemptOID x && r.isSome
  [[valueIf ok d.totalOID,checkIf (exemptOID x && !ok) "Verify exempt accrual periods"],
   [valueIf ok d.gross],[valueIf ok d.taxExemptBasis,valueIf ok d.basisAfter],
   [traceIf ok "Special definitions"],[valueIf ok d.totalOID,traceIf ok "Ignore de minimis and adjust test rate for exemption"],
   [traceIf ok "Obligation exempt under §1275(a)(3)"],
   [traceIf (ok && shortYield x) "Use corresponding §1283(b) short daily portions"]]

def premiumExample (taxFree : Bool) : CouponYield :=
  let issue : PricedIssue :=
    {terms := .privatePrice 100000,issuance := ⟨2024,12,31⟩,maturity := ⟨2026,12,31⟩,
     redemption := 121000,publicOffer := false,exempt103 := taxFree,pricingDatesAndExclusionsVerified := true}
  let d := Markets.soldWithPremium 107000
  {debt := issue,periods := d.thisYearOIDPeriod.toList.map (fun p => ⟨p,none⟩),
   bought := true,pricePaid := 107000,adjustedIssueWhenBought := 100000,redemptionRemainingWhenBought := 121000,
   basisBeforeNewOID := 107000,scheduleAndAdjustmentsVerified := true}

theorem acquisition_premium_and_exempt_basis :
    (calculateAnnualOID (premiumExample false)).map (·.taxable) =
      some (Markets.annualOID (Markets.soldWithPremium 107000)) ∧
    calculateAnnualOID (premiumExample true) = some ⟨21000,10000,6667,0,6667,113667⟩ :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
