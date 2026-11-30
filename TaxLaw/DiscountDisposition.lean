import TaxLaw.TaxableBondYield

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)
open Markets (Entry DiscountBond)

inductive SuccessorDebt where
  | basisFollows | distribution732 | exchangedDiscountBond | exchangedOther
  deriving Repr, DecidableEq, ToJson, FromJson

inductive DebtEvent where
  | stillHeld
  | scheduledPrincipal (payment : Nat)
  | sale (proceeds : Nat)
  | deemedDisposition (fairValue : Nat)
  | limitedRecognition (basis : SuccessorDebt) (gainOtherwiseRecognized : Nat)
  deriving Repr, ToJson, FromJson

structure BorrowingCosts where
  cost : Nat := 0
  carryIn : Nat := 0
  releaseAgainstNetIncome : Bool := false
  bank : Bool := false
  deriving Repr, ToJson, FromJson

/-- Election dates are the first day of the first effective year.
    Each instrument carries its original acquisition date through
    transferred-basis transactions. Supply adjusted basis after all
    prior inclusions, previous principal payments and current OID. -/
structure SecondaryDebt where
  issue : PricedIssue
  acquired : Date
  asOf : Date
  purchaseBasis : Nat
  priorGrossOIDAtPurchase : Nat := 0
  beforeCurrentMarketIncome : Nat
  taxableCouponAndOID : Nat
  savingsBond : Bool := false
  installment453B : Bool := false
  originalOrCarryoverFromOriginal : Bool := false
  originalDiscountPurchase1012 : Bool := false
  reorganizationForMarketDiscount : Bool := false
  oldSameTermAndYield : Bool := false
  election : Option Date := none
  constantYield : Bool := false
  amortizingPrincipal : Bool := false
  /-- Cumulative through the current event and through year
      opening. For level instruments ratable accrual is automatic. -/
  prescribedAccrual : Option (Nat × Nat) := none
  usedOnPriorPrincipal : Nat := 0
  borrowing : BorrowingCosts := {}
  event : DebtEvent
  classificationBasisAndAnySpecialLimitsVerified : Bool
  deriving Repr, ToJson, FromJson

def secondaryTerms (x : SecondaryDebt) : Option DiscountBond := do
  let q := x.issue
  let original ← discountAtIssue q
  guard (x.classificationBasisAndAnySpecialLimitsVerified && x.asOf.valid2025 &&
    Markets.possible q.issuance x.acquired && Markets.possible x.acquired x.asOf &&
    x.acquired.stamp<q.maturity.stamp && x.asOf.stamp≤q.maturity.stamp &&
    x.election.all (fun d => d.valid && d.month==1 && d.day==1))
  let exempt := q.exempt103 || q.exemptRegardlessOfHolder
  let oid := if exempt then original.nominal else original.original
  guard (x.priorGrossOIDAtPurchase ≤ oid)
  let revised := if oid>0 then some (original.allocated+x.priorGrossOIDAtPurchase) else none
  let discountPurchase := x.originalDiscountPurchase1012 && x.purchaseBasis<original.allocated
  let originalOnly := x.originalOrCarryoverFromOriginal && !discountPurchase && !x.reorganizationForMarketDiscount
  let excepted := !Markets.laterYear q.issuance q.maturity || x.savingsBond || x.installment453B
  guard (!x.oldSameTermAndYield || x.reorganizationForMarketDiscount)
  return ⟨q.redemption,revised,x.purchaseBasis,Markets.completeYears x.acquired q.maturity,originalOnly,
    excepted,exempt,x.election.any (·.stamp ≤ x.acquired.stamp)⟩

def accruedMarketAmounts (x : SecondaryDebt) (spread : Nat) : Option (Nat × Nat) := do
  if spread == 0 then return (0,0)
  if x.constantYield || x.amortizingPrincipal then
    let (toDate,prior) ← x.prescribedAccrual
    guard (prior≤toDate && toDate≤spread && (x.acquired.year<2025 || prior==0))
    return (toDate,prior)
  let through := fun date => Markets.overDays spread x.acquired date x.issue.maturity
  return (through x.asOf,through ⟨2024,12,31⟩)

def canRecoup (x : SecondaryDebt) (b : DiscountBond) :=
  !b.currentInclusionElection && !(x.oldSameTermAndYield && x.originalOrCarryoverFromOriginal)

structure SecondaryAmounts where
  marketDiscount : Nat
  accrued : Nat
  increaseAtStart : Nat
  annualElection : Nat
  ordinaryNow : Nat
  unrecoveredAtTransfer : Nat
  adjustedAtEvent : Nat
  principalLeftInBasis : Nat
  timing : Option Markets.InterestResult
  income : Entry
  deriving Repr, DecidableEq, ToJson

def priceSecondary (x : SecondaryDebt) : Option SecondaryAmounts := do
  let b ← secondaryTerms x
  let spread := Markets.marketSpread b
  let (toDate,start) ← accruedMarketAmounts x spread
  let recover := canRecoup x b
  guard (x.usedOnPriorPrincipal ≤ toDate && (recover || x.usedOnPriorPrincipal==0))
  let current := toDate-start
  let elected := if b.currentInclusionElection then current else 0
  let adjusted := x.beforeCurrentMarketIncome+elected
  let amount := match x.event with
    | .stillHeld => 0
    | .scheduledPrincipal p | .limitedRecognition _ p => p
    | .sale p | .deemedDisposition p => p-adjusted
  let ordinary := if recover then Markets.accruedNow ⟨toDate,x.usedOnPriorPrincipal,amount,false⟩ else 0
  let status : Markets.EndStatus := match x.event with
    | .stillHeld | .scheduledPrincipal _ => .held
    | .sale _ => .sold
    | .deemedDisposition _ => .nonrecognition ordinary
    | .limitedRecognition _ g => .nonrecognition g
  let transfer := match x.event with
    | .limitedRecognition .. => if recover then toDate-x.usedOnPriorPrincipal-ordinary else 0
    | _ => 0
  let balance := match x.event with
    | .scheduledPrincipal p => adjusted-(p-ordinary)
    | _ => adjusted
  let capital : Int := match x.event with
    | .sale p => (p:Int)-adjusted-ordinary
    | .scheduledPrincipal p => (p-ordinary-adjusted:Nat)
    | .limitedRecognition _ g => g-ordinary
    | _ => 0
  let interest := elected+ordinary+x.taxableCouponAndOID
  let costs := x.borrowing
  let financing := Markets.InterestLimit.mk costs.cost interest current costs.carryIn
    costs.releaseAgainstNetIncome status
  let tested := spread>0 && !b.currentInclusionElection && !b.taxExempt
  let timing := if tested then some (Markets.interestTiming financing) else none
  let e := {Markets.categorized (Markets.laterYear x.acquired x.asOf) capital with interest}
  return ⟨spread,toDate,start,elected,ordinary,transfer,adjusted,balance,timing,e⟩

def discountInMarket (price : Nat) : SecondaryDebt :=
  let d := Markets.soldDiscount price
  let issue : PricedIssue :=
    {terms := .privatePrice 100000,issuance := ⟨2021,1,10⟩,maturity := d.maturity,
     redemption := 100000,publicOffer := false,pricingDatesAndExclusionsVerified := true}
  {issue,acquired := d.acquired,asOf := d.sold,purchaseBasis := price,
   beforeCurrentMarketIncome := price,taxableCouponAndOID := d.separatelyTaxableCoupon,
   event := .sale d.priceExInterest,classificationBasisAndAnySpecialLimitsVerified := true}

def debtInExchange : SecondaryDebt :=
  {discountInMarket 90000 with
   event := .limitedRecognition .exchangedOther 2000,
   borrowing := ⟨7000,3000,false,false⟩}

theorem ordinary_market_interest_plus_capital :
    (priceSecondary (discountInMarket 99000)).map (·.income) =
      some (Markets.debtStatement (Markets.soldDiscount 99000)).income ∧
    (priceSecondary (discountInMarket 99001)).map (·.ordinaryNow) = some 0 ∧
    (priceSecondary debtInExchange).map (fun v =>
      (v.ordinaryNow,v.ordinaryNow+v.unrecoveredAtTransfer==v.accrued,
       v.timing.any (fun t => t.drawn == 2000 && t.availableNow+t.remainder==10000))) =
      some (2000,true,true) := by decide +kernel

end TaxLaw.BusinessCreditsLaw
