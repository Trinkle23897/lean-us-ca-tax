import TaxLaw.ReviewProcedureCommon
import TaxLaw.RepurchasedStockLevy
import TaxLaw.ExpatriatedEquityCharge

namespace TaxLaw.ReviewProcedure
open Lean BusinessCreditsLaw
open California (Date)

structure StockClass where
  stockForFederalTaxAtIssue : Bool
  preferred : Bool := false
  additionalTier1 : Bool := false
  commonEquityTier1 : Bool := false
  votes : Bool := true
  limitedPreferredDividends : Bool := false
  significantGrowthParticipation : Bool := true
  liquidationOrRedemptionAboveIssueAndReasonablePremium : Bool := false
  convertible : Bool := false
  deriving Repr, ToJson, FromJson

def StockClass.counts (s : StockClass) :=
  let tier1 := s.additionalTier1 && !s.commonEquityTier1
  let preferred1504 := !s.votes && s.limitedPreferredDividends && !s.significantGrowthParticipation &&
    !s.liquidationOrRedemptionAboveIssueAndReasonablePremium && !s.convertible
  s.stockForFederalTaxAtIssue && !(s.preferred && (tier1 || preferred1504))

/-- Nonoverlapping domestic capital and profits interests, measured after
    proportionate look-through. Each foreign corporation in the ownership
    path must be controlled by domestic entities in aggregate. -/
structure DomesticInterest where
  capitalBP : Nat
  profitsBP : Nat
  foreignCorporationDomesticControlBP : List Nat
  solelyThroughIssuer : Bool
  deriving Repr, ToJson, FromJson

def domesticInterests (paths : List DomesticInterest) : Option Nat := do
  guard (paths.all (fun p => p.capitalBP ≤ 10000 && p.profitsBP ≤ 10000 &&
    p.foreignCorporationDomesticControlBP.all (· ≤ 10000)))
  let eligible := paths.filter (fun p => !p.solelyThroughIssuer &&
    p.foreignCorporationDomesticControlBP.all (· > 5000))
  let held : Nat := max (eligible.map (·.capitalBP)).sum (eligible.map (·.profitsBP)).sum
  guard (held ≤ 10000)
  return held

structure DealerLot where
  dealer475 : Bool
  heldForCustomerSale : Bool
  ordinaryHoldingPeriodAndDisposition : Bool
  transferredWithinIssuerGroup : Bool
  transferredToAnotherDealerUnderSameConditions : Bool
  deriving Repr, ToJson, FromJson

def DealerLot.exempt (d : DealerLot) :=
  d.dealer475 && d.heldForCustomerSale && d.ordinaryHoldingPeriodAndDisposition &&
    (!d.transferredWithinIssuerGroup || d.transferredToAnotherDealerUnderSameConditions)

structure OverseasBuy where
  onDate : Date
  byThisTaxpayer : Bool
  instrument : StockClass
  acquisition : AffiliateStockBuy
  partnerInterests : List DomesticInterest := []
  dealer : Option DealerLot := none
  deriving Repr, ToJson, FromJson

def resolveBuyer (b : OverseasBuy) : Option OverseasBuy := do
  let a := b.acquisition
  guard (b.onDate.valid2025 && a.ownershipBP ≤ 10000 &&
    a.electedTransitionalFivePercentOn.all (· == b.onDate))
  let us ← domesticInterests b.partnerInterests
  return {b with acquisition := {a with partnershipDomesticBP := us}}

inductive EmployeeDelivery where
  | ownEmployeeForServices | otherEmployee | planContribution | withheld | settledWithoutStock
  deriving Repr, DecidableEq, ToJson, FromJson

structure StockDelivery where
  instrument : StockClass
  issuedFMV : Nat
  delivery : EmployeeDelivery
  applicableIssuerStatusDuringDelivery : Bool
  nonStockLegalFormToKnownTenPercentHolder : Bool := false
  secRegisteredOffering : Bool := false
  boughtBackAndIdentifiedOnThisReturn : Bool := false
  deriving Repr, ToJson, FromJson

def employeeNetting (d : StockDelivery) :=
  if d.instrument.counts && d.delivery == .ownEmployeeForServices &&
    ((d.applicableIssuerStatusDuringDelivery &&
      (!d.nonStockLegalFormToKnownTenPercentHolder || d.secRegisteredOffering)) ||
     (d.nonStockLegalFormToKnownTenPercentHolder && !d.secRegisteredOffering &&
      d.boughtBackAndIdentifiedOnThisReturn)) then d.issuedFMV else 0

structure PlanContribution where
  instrument : StockClass
  -- Value of the unclaimed same-class shares at average repurchase price,
  -- or different-class shares at FMV when contributed, under (l)(3)(iii).
  amountDollars : Nat
  received : Date
  reportedAsLastDayOfTaxYear : Bool
  formFilingDeadline : Date
  deriving Repr, ToJson, FromJson

def planCredit (p : PlanContribution) : Option Nat := do
  guard (p.received.valid && p.formFilingDeadline.valid)
  let timely := p.received.year == 2025 || (p.received.year > 2025 &&
    p.received.stamp ≤ p.formFilingDeadline.stamp && p.reportedAsLastDayOfTaxYear)
  return if p.instrument.counts && timely then p.amountDollars else 0

/-- §4501(d)(1) for one applicable foreign issuer in the 2025 calendar year
    of the buyer. Exclude §4501(d)(2) repurchases from this computation. -/
structure OverseasRepurchase where
  surrogateCoveredDuringPeriod : Bool
  purchasesDuringIssuerStatus : List OverseasBuy
  issuerStockProvidedByTaxpayer : List StockDelivery
  contributionsNotClaimedAsDealer : List PlanContribution
  deriving Repr, ToJson, FromJson

def yearForBuyer (x : OverseasRepurchase) : Option RepurchaseTotal := do
  guard (!x.surrogateCoveredDuringPeriod)
  let buyers ← x.purchasesDuringIssuerStatus.mapM resolveBuyer
  let selected := buyers.filter (fun b => b.instrument.counts && affiliateScope4501 .foreignIssuer b.acquisition)
  let own := selected.filter (·.byThisTaxpayer)
  let total (bs : List OverseasBuy) := (bs.map (·.acquisition.amount)).sum
  let dealers := total (own.filter (fun b => b.dealer.any DealerLot.exempt))
  let credits ← x.contributionsNotClaimedAsDealer.mapM planCredit
  let pension := min (total own - dealers) credits.sum
  settleRepurchase {
    kind := .foreignIssuer, directRedemptions := 0, similarAcquisitions := 0,
    affiliateTransactions := own.map (·.acquisition), otherApplicableAffiliatesForThresholdOnly := total selected - total own,
    contributedToEligiblePlans := pension, ordinaryCourseDealer := dealers,
    applicableEmployeesOnly := (x.issuerStockProvidedByTaxpayer.map employeeNetting).sum}

def foreignStockTerms (x : OverseasRepurchase) : Findings :=
  if x.surrogateCoveredDuringPeriod then
    [showIf true (.reference "US:4501/d/2"),
     showIf true (.duty "Apply §58.4501-7(d) to the expatriated entity, with credit for another expatriated entity's full payment and filing")]
  else match yearForBuyer x with
  | none => [showIf true (.missing "2025 purchase dates, domestic partner ownership chains, elections and plan contribution dates")]
  | some r =>
    [showIf true (.units "all applicable affiliates before reductions, dollars" r.thresholdBasis),
     showIf true (.units "this affiliate's qualifying purchases, dollars" r.buyerGross),
     showIf true (.units "this affiliate's nettable employee deliveries, dollars" r.issuance),
     showIf true (.barred "Multiple exceptions for the same purchase, RIC/REIT exemption, and CSFC-only reorganization or dividend exceptions"),
     showIf true (.cents r.dutyCents)]

def commonShare : StockClass := {stockForFederalTaxAtIssue := true}
def foreignYear (first : StockClass) (bp : Nat) : OverseasRepurchase :=
  ⟨false,
   [ {onDate := ⟨2025,11,24⟩, byThisTaxpayer := true, instrument := first,
      acquisition := ⟨500000,true,5001,true,true,bp,none⟩,
      partnerInterests := [⟨0,bp,[5001],false⟩]},
     {onDate := ⟨2025,6,30⟩, byThisTaxpayer := false, instrument := commonShare,
      acquisition := ⟨500001,false,10000,true,false,0,none⟩} ],
   [⟨commonShare,20000,.ownEmployeeForServices,true,false,false,false⟩],[]⟩

def foreignStockRule : ReviewEvidence.Rule := ReviewEvidence.rule foreignStockTerms (foreignYear commonShare 1000)

theorem preferred_and_partner_limits :
    let preferred := {commonShare with
      preferred := true, votes := false,
      limitedPreferredDividends := true, significantGrowthParticipation := false}
    (yearForBuyer (foreignYear commonShare 1000)).map (·.dutyCents) = some 480000 ∧
    (yearForBuyer (foreignYear commonShare 999)).map (·.dutyCents) = some 0 ∧
    (yearForBuyer (foreignYear preferred 1000)).map (·.dutyCents) = some 0 ∧
    (yearForBuyer (foreignYear {preferred with convertible := true} 1000)).map (·.dutyCents) = some 480000 ∧
    !(DealerLot.mk true true true true false).exempt := by decide +kernel

inductive AwardBeneficiary where
  | individual | spouse | ancestor | linealDescendant | wholeOrHalfSibling | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure StockAwardEvidence where
  award : InversionEquity
  servicePaymentOrPropertyRightBasedOnGroupStock : Bool
  heldFor : AwardBeneficiary
  valueIgnoringLapseRestrictions : Nat
  permanentRestrictionAdjustedValue : Option Nat
  indirectCompanyTaxPaymentDollars : Nat
  exercisedOptionWith83InclusionByMoveOrOtherFullRecognition : Bool
  deriving Repr, ToJson, FromJson

def underlyingAward (x : StockAwardEvidence) : InversionEquity :=
  {x.award with
    stockLinkServiceAndIndividualOrFamily := x.servicePaymentOrPropertyRightBasedOnGroupStock && x.heldFor != .other
    exemptRealizationDate := if x.exercisedOptionWith83InclusionByMoveOrOtherFullRecognition then
      x.award.exemptRealizationDate else none
    valueAtStatutoryDate := x.permanentRestrictionAdjustedValue.getD x.valueIgnoringLapseRestrictions
    companyTaxPaid := x.award.companyTaxPaid + x.indirectCompanyTaxPaymentDollars}

def inversionTerms (x : StockAwardEvidence) : Findings :=
  let t := underlyingAward x
  let eventOK := match t.event with
    | .heldOnMove => true
    | .cancelled d | .laterGrant d _ => d.valid
  let impossibleDate := t.exemptRealizationDate.any fun d =>
    match t.event with
    | .laterGrant grant false => d.stamp < grant.stamp
    | .cancelled stop => stop.stamp < d.stamp
    | _ => false
  if !eventOK || (x.exercisedOptionWith83InclusionByMoveOrOtherFullRecognition &&
      !t.exemptRealizationDate.any Date.valid) then
    [showIf true (.missing "Valid grant, cancellation or recognition transaction date")]
  else if impossibleDate then
    [showIf true (.conflict "Realization before grant or after cancellation of the same award")]
  else match insiderBill t with
  | none => [showIf true (.missing "2025 expatriation date, insider status date and exercise date")]
  | some bill =>
    [showIf true (.finding "Specified compensation in the 12-month window" (taxableAward t)),
     showIf (t.companyTaxPaid > 0 && liableInsider t) (.barred "Deduction for direct or indirect company payment of this tax"),
     showIf true (.cents bill)] ++
    (stockDate4985 t).toList.map (fun day => showIf (taxableAward t) (.date day))

def familyAward (day : Nat) : StockAwardEvidence :=
  ⟨newGrant day,true,.wholeOrHalfSibling,60000,none,0,false⟩
def inversionRule : ReviewEvidence.Rule := ReviewEvidence.rule inversionTerms (familyAward 30)

theorem indirect_family_award_and_company_payment :
    insiderBill (underlyingAward (familyAward 30)) = some 0 ∧
    insiderBill (underlyingAward {familyAward 29 with indirectCompanyTaxPaymentDollars := 15000}) =
      some 1500000 ∧
    insiderBill (underlyingAward {familyAward 29 with heldFor := .other}) = some 0 := by decide +kernel

theorem realization_before_new_grant :
    let x := {familyAward 29 with
      award := {newGrant 29 with exemptRealizationDate := some ⟨2025,5,30⟩}
      exercisedOptionWith83InclusionByMoveOrOtherFullRecognition := true}
    inversionTerms x =
      [showIf true (.conflict "Realization before grant or after cancellation of the same award")] := by
  rfl

end TaxLaw.ReviewProcedure
