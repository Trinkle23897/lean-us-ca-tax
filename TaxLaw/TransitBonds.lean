import TaxLaw.RegionalFuel
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
def noteCap (authorized sold outstanding : Nat) := authorized-sold-outstanding
def mayAnticipate (amount authorized sold outstanding : Nat) (original last : Date)
 (issuedAsBond : Bool) :=
 amount>0 && amount ≤ noteCap authorized sold outstanding && issuedAsBond &&
 original.valid && last.valid && original.stamp ≤ last.stamp && last.stamp ≤ (months original 60).stamp
theorem no_overissue (a cap sold owed : Nat) (d e : Date) (proc : Bool)
 (h : mayAnticipate a cap sold owed d e proc) : sold+owed+a ≤ cap := by
 simp only [mayAnticipate,noteCap,Bool.and_eq_true,decide_eq_true_eq] at h
 grind
def defeasedTest (principal interest setAsideForExcludedBonds proceeds : Nat) :=
 decide (principal+interest-setAsideForExcludedBonds ≤ proceeds)
def capital_8513 : Article "CA:8513" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat × Nat × Nat =>
    let (requested,capitalInPlan,taxAndDurationShown,principal,interest,fullyDefeased,estimatedTax) := q
    (requested && capitalInPlan,taxAndDurationShown && defeasedTest principal interest fullyDefeased estimatedTax))⟩
def priority_8514 : Article "CA:8514" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (authorizedWithTax,pledge,expressLimitation) := q
    (authorizedWithTax,authorizedWithTax && pledge && !expressLimitation))⟩
def issuance_8515 : Article "CA:8515" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Nat =>
    let (yes,votes,issued,proposed,authorized) := q
    atLeastTwoThirds yes votes && proposed+issued≤authorized)⟩
def resolution_8516 : Article "CA:8516" :=
  ⟨onFacts (fun q : Bool × Nat × Date × Date × Nat × Nat × List Nat =>
    let (purposesEstimatePrincipalFormStated,postConstructionInterestMonths,maxMaturity,endTax,maxRate,legalRate,denominations) := q
    purposesEstimatePrincipalFormStated && postConstructionInterestMonths≤36 && maxMaturity.valid && endTax.valid && maxMaturity.stamp≤endTax.stamp && maxRate≤legalRate && !denominations.isEmpty && denominations.all (· ≥ 5000))⟩
def interest_8517 : Article "CA:8517" :=
  ⟨onFacts (fun q : List Nat × Nat × Nat =>
    let (rates,legalMax,firstPeriodMonths) := q
    rates.all (· ≤ legalMax) && firstPeriodMonths≤12)⟩
def earlyRedemption_8518 : Article "CA:8518" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (resolutionPermits,withinTerms,printedOrRecites) := q
    resolutionPermits && withinTerms && printedOrRecites)⟩
def payment_8519 : Article "CA:8519" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (lawfulUSD,atTreasurerOrDesignatedPlace) := q
    lawfulUSD && atTreasurerOrDesignatedPlace)⟩
def formalities_8520 : Article "CA:8520" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (datedAndSequential,chairOrVice,auditorBondAndCoupons,sealIfAny,_subsequentDeparture,_reproduced) := q
    datedAndSequential && chairOrVice && auditorBondAndCoupons && sealIfAny)⟩
def sale_8521 : Article "CA:8521" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (perResolution,_belowPar,_private) := q
    perResolution)⟩
def delivery_8522 : Article "CA:8522" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (cash,bankCredit,_elsewhere) := q
    cash || bankCredit)⟩
def bondFund_8523 : Article "CA:8523" :=
  ⟨onFacts (fun q : Nat × Nat × Bool × Bool =>
    let (accruedAndPremia,otherUnspent,completed,buyBack) := q
    (accruedAndPremia+(if completed && !buyBack then otherUnspent else 0),if completed && buyBack then otherUnspent else 0,completed && buyBack))⟩
def refundAmount_8524 : Article "CA:8524" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Nat × Bool =>
    let (principal,premium,refundingCost,newInterest,oldInterest,choosesOld) := q
    principal+premium+refundingCost+(if choosesOld then oldInterest else newInterest))⟩
def anticipation_8525 : Article "CA:8525" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Date × Date × Bool × Nat =>
    let (proposed,authorized,sold,notes,original,renewedThrough,properSale,unpaidPI) := q
    (mayAnticipate proposed authorized sold notes original renewedThrough properSale,unpaidPI))⟩
def investment_8526 : Article "CA:8526" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (listedFund,districtInvestment,districtCollateral) := q
    (listedFund || districtInvestment,districtCollateral))⟩
end TaxLaw.FuelSale
