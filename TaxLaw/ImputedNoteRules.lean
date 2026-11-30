import TaxLaw.SaleDebtRates

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw Markets

def emptySeller : SellerNote := ⟨false,0,0,0,0,false,0,0,none,false,none,false,false,false⟩

def principalRows (x : SaleFinancing) : TradeRows :=
  let priced := pricingFacts x
  let p := priced.getD emptySeller
  let result := issue1274 p
  let ok := priced.isSome
  let triggered := ok && result.isSome
  let n := notePrincipal p
  let imputed := p.potentialAbuseNetFMV.getD p.presentValueAtRequiredRate
  let test := semiannualTestRate p
  let abuse := ok && x.abuseNetValue.isSome
  let reason := fun k => abuse && x.abuseNetValue.any (·.1 == k)
  let category := x.exemption
  let farm := x.farmPriceCeiling.any (· ≤ 1000000)
  let saleDate := x.sale
  let window := x.binding.getD saleDate
  let lease := ok && x.leaseback
  let exception := p.principalResidenceOrMarketOrContingent1235Or483e || farm ||
    p.aggregatePrincipalAndInterestAndOtherConsideration ≤ 250000
  [[valueIf triggered n,traceIf (triggered && x.borrowerPersonalUse) "Lender pricing only under §1275(b)(1)",
    checkIf (!ok) "Check sale window, half-year payment schedule and note classification"],
   [valueIf (triggered && p.adequateInterest) x.stated],[valueIf (triggered && !p.adequateInterest) imputed],
   [valueIf ok imputed],[valueIf (ok && !abuse) p.presentValueAtRequiredRate],
   [countIf (ok && !abuse) x.payments.length],[dateIf ok saleDate],[ratioIf ok test 10000],
   [valueIf abuse imputed],[traceIf abuse "Abusive pricing exception"],
   [traceIf (reason .shelter) "Tax shelter"],[traceIf (abuse && !reason .shelter) "Regulatory category"],
   [traceIf (reason .recentSale) "Recent sale"],[traceIf (reason .nonrecourse) "Nonrecourse borrowing"],
   [traceIf (reason .beyondUsefulLife) "Financing beyond economic life"],[traceIf (reason .prescribed) "Other category"],
   [traceIf abuse "Require prescribed tax-avoidance potential"],
   [traceIf (ok && beforeElection p) "Property consideration before joint election"],
   [valueIf (ok && p.amountAtMaturity>n) (p.amountAtMaturity-n)],
   [valueIf (ok && p.adequateInterest) x.stated],[valueIf (ok && !p.adequateInterest) imputed],
   [countIf (ok && p.exceedsSixMonths) (6*lastInstallment x.payments)],
   [traceIf (ok && p.adequateInterest) "Stated principal at most imputed principal"],
   [traceIf (ok && exception) "Excluded sale"],
   [valueIf (ok && farm) (x.farmPriceCeiling.getD 0)],
   [traceIf (category == .farmer) "Individual, estate or testamentary trust farm seller"],
   [traceIf (category == .farmCorporation) "Eligible small corporation"],
   [traceIf (category == .farmPartnership) "Eligible farm partnership"],
   [valueIf (ok && farm) 1000000],[traceIf (category == .residence) "Individual's principal residence"],
   [valueIf (ok && p.aggregatePrincipalAndInterestAndOtherConsideration ≤ 250000)
       p.aggregatePrincipalAndInterestAndOtherConsideration],
   [valueIf ok (p.aggregatePrincipalAndInterestAndOtherConsideration-x.otherValue)],
   [valueIf ok x.otherValue],[dateIf ok saleDate,traceIf ok "Other consideration at fair market value"],
   [valueIf ok p.aggregatePrincipalAndInterestAndOtherConsideration],
   [traceIf (category == .market) "Section 1273(b)(3) governs"],
   [traceIf (category == .contingentPatent) "Contingent §1235 payment"],
   [traceIf (category == .relatedLand) "Apply §483(e) to eligible land portion"],
   [traceIf (x.assumed || x.propertySubjectToDebt) "Test debt modification"],
   [traceIf x.assumed "Assumed debt"],[traceIf x.propertySubjectToDebt "Property subject to existing debt"],
   [traceIf (!changedAssumption x) "Ignore unchanged assumed debt under §§1274 and 483"],
   [ratioIf ok test 10000],
   [countIf ok x.termForAFRMonths,traceIf ok (if x.termForAFRMonths ≤ 36 then "Short-term"
     else if x.termForAFRMonths ≤ 108 then "Mid-term" else "Long-term")],
   [dateIf ok saleDate],[traceIf ok "IRS monthly Table 1"],
   [traceIf (ok && x.termForAFRMonths ≤ 36) "Short federal obligation yield"],
   [traceIf (ok && x.termForAFRMonths > 36) "Comparable longer maturity yield"],
   [checkIf (ok && x.termForAFRMonths ≤ 12) "Check alternative short instrument rate if applicable"],
   [ratioIf ok test 10000,traceIf ok "Use lower three-month sale and qualifying contract windows"],
   [dateIf ok window,ratioIf ok ((threeMonthAFR window x.termForAFRMonths x.leaseback).getD 0) 10000],
   [countIf ok x.termForAFRMonths,traceIf ok "Include renewal and extension rights"],
   [ratioIf lease test 10000,ratioIf lease 110 100],
   [traceIf lease "Exclude §1274A"],[traceIf lease "Planned leaseback by transferor or related person"]]

def cashNoteRows (x : SaleFinancing) : TradeRows :=
  let priced := pricingFacts x
  let p := priced.getD emptySeller
  let ok := priced.isSome
  let covered := ok && qualifiedNote p
  let initial := ok && payAsCash p
  let cash := initial && !x.transferredToAccrualTaxpayer
  let shifted := initial && !cash
  let amount := p.statedPrincipalRelatedSeries
  [[ratioIf covered (semiannualTestRate p) 10000,checkIf (!ok) "Verify installment schedule and rates"],
   [valueIf covered amount,traceIf x.leaseback "§1274(e) excludes the sale-leaseback"],
   [traceIf cash "Cash method debt"],[traceIf cash "Exclude §1274"],
   [traceIf cash "Both parties take interest on the cash method"],
   [traceIf initial "Qualified cash election made"],[valueIf (covered && amount≤5211900) amount],
   [traceIf x.qualifyingCashLender "Nondealer lender using a nonaccrual method"],
   [traceIf (ok && beforeElection p) "Section 1274 applies absent election"],
   [traceIf x.jointElection "Borrower and lender elected jointly"],
   [traceIf cash "Cash treatment continues for successors"],
   [traceIf shifted "Accrual-method transfer ends cash treatment prospectively"],
   [traceIf initial "Apply abusive-situation pricing to §483"],
   [traceIf ok "Aggregate related series"],[valueIf ok p.aggregatePrincipalAndInterestAndOtherConsideration],
   [valueIf ok amount],[valueIf ok 7296700,valueIf ok 5211900],
   [valueIf ok 2800000,valueIf ok 2000000],[countIf ok 1988],[valueIf ok 100],
   [traceIf covered "Implement §1274A regulations"],[traceIf covered "Coordinate with §§483 and 1274"],
   [traceIf initial "Apply anti-abuse rules"],[checkIf shifted "Recompute subsequent accrual periods after transfer"]]

def cashFinancedSale (totalPrincipal : Nat) : SaleFinancing :=
  {decemberInstallment false with
    otherNotePrincipal := totalPrincipal-300000,otherNotePayments := totalPrincipal-300000,jointElection := true}

theorem index_limits_use_whole_series :
    (pricingFacts (cashFinancedSale 5211900)).map payAsCash = some true ∧
    (pricingFacts (cashFinancedSale 5211901)).map payAsCash = some false ∧
    (pricingFacts (cashFinancedSale 7296700)).map qualifiedNote = some true ∧
    (pricingFacts (cashFinancedSale 7296701)).map qualifiedNote = some false ∧
    (pricingFacts {decemberInstallment true with jointElection := true}).map payAsCash = some false :=
    by decide +kernel

end TaxLaw.BusinessCreditsLaw
