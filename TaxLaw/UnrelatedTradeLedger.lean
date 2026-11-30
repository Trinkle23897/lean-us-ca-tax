import TaxLaw.MarketEntries
import TaxLaw.ExemptReturnsTogether
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive PassiveSource where
  | dividend | royalty | loanCharges | excludedGain | inventory | dealer | rental | governmentResearch | institutionalResearch | fundamentalResearch | licensedCFC | licensedServices | electricity | dues | partnerships | sCorporation
  deriving Repr, DecidableEq, ToJson, FromJson

inductive DebtTrigger where
  | present | beforeLoan | foreseeableLater | mortgage | excluded
  deriving Repr, DecidableEq, ToJson, FromJson

inductive EligibleHolder where
  | higherEd | qualifiedTrust | title501c25 | retirementAccount | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure ReserveFor501 where
  classNumber : Nat
  exemptDues : Nat
  earnedOther : Nat
  set170 : Nat
  afterReserve : Nat
  benefitAssets419 : Nat
  allowed419 : Nat
  exceptOldIncome : Nat
  diverted : Nat
  salePrice : Nat
  assetBasis : Nat
  replacementCost : Nat
  costOther : Nat
  actsForRecipient : Bool
  allEmployersExemptFiveYears : Bool
  directReplacementInWindow : Bool
  eligiblePostInsurance : Bool
  deriving Repr, ToJson, FromJson

structure ControlledReceipt where
  specified : Nat
  reductionInNet : Nat
  earlyExcess : Nat
  price482 : Nat
  maxOwnershipBP : Nat
  connectedCost : Nat
  beforeContract : Bool
  qualifiedRenewal : Bool
  nonExemptControlled : Bool
  deriving Repr, ToJson, FromJson

structure CleanupSite where
  acquiredIn : Nat
  eligibleCost : Nat
  cleanFMV : Nat
  priorExcluded : Nat
  interestDueCents : Nat
  electionTotalAndCount : Option (Nat × Nat)
  unrelatedToBoth : Bool
  notCERCLALiable : Bool
  eligiblePartnershipProof : Bool
  qualifiedBrownfieldOfficial : Bool
  completionCertifiedWithinYear : Bool
  costsScreened : Bool
  electionStillValid : Bool
  deriving Repr, ToJson, FromJson

structure TaxableModification where
  source : PassiveSource
  gross : Nat
  cost : Nat
  loanNoticeDays : Nat
  annualDues : Nat
  excessDistributionsBasis : Nat
  netServiceIncome : Nat
  unrelatedServiceIncome : Nat
  forForeign : Bool
  usSourceOrConnected : Bool
  qualifiesExclusion : Bool
  collateralAndSameSecurity : Bool
  religiousLicense1959 : Bool
  insuranceForOrganization : Bool
  esopEmployerStock : Bool
  deriving Repr, ToJson, FromJson

structure InstitutionalDebt where
  holder : EligibleHolder
  leasedBP : Nat
  largestIncomeBP : Nat
  smallestLossBP : Nat
  principal : Nat
  unpaidSellerInstitutionDebt : Nat
  maximumPV : Nat
  contingentTotal : Nat
  fixedPrice : Bool
  independentRepayment : Bool
  relatedSaleToTrust : Bool
  leaseToSellerOrSponsor : Bool
  leaseCommercial : Bool
  financingByRelated : Bool
  commerciallyFinanced : Bool
  partnership : Bool
  allPartnersNoUBIT : Bool
  qualified168 : Bool
  allocationsSubstantial : Bool
  distressedForeclosureOrdinary : Bool
  deriving Repr, ToJson, FromJson

structure DebtTests where
  origin : DebtTrigger
  excludedUse : Bool
  inherentInMission : Bool
  bequestNoPayOrAssumption : Bool
  mortgageGiftNoPayOrAssumption : Bool
  annuityOnly : Bool
  fixedWithoutBounds : Bool
  federallyInsuredMortgage : Bool
  sbicSBA : Bool
  futureLand : Bool
  neighborhood : Bool
  church : Bool
  conversionProvedBeforeDeadline : Bool
  confidenceAfterFive : Bool
  eligibleStructure : Bool
  businessLease : Bool
  heldMonths : Nat
  giftMortgageElapsedMonths : Nat
  donorElapsedMonths : Nat
  annuityLives : Nat
  annuityValue : Nat
  realtyValue : Nat
  singleExemptBP : Nat
  combinedExemptBP : Nat
  institutional : Option InstitutionalDebt
  deriving Repr, ToJson, FromJson

structure DistressedProperty where
  eligibleForeclosureAcquisition : Bool
  timelyNineDesignation : Bool
  soldBeforeThirtyOrExtended : Bool
  markedValue : Nat
  transactionValue : Nat
  improvement : Nat
  netSales : Nat
  deriving Repr, ToJson, FromJson

def benefitSetAside (x : ReserveFor501) :=
   let room := if x.allEmployersExemptFiveYears then x.afterReserve
     else x.exceptOldIncome+(x.allowed419-x.benefitAssets419)
   if x.classNumber == 9 || x.classNumber == 17 then min room x.afterReserve
   else if x.classNumber == 19 && x.eligiblePostInsurance then x.afterReserve else 0

def propertyResale (x : ReserveFor501) :=
   let gain := x.salePrice-x.assetBasis
   if [7,9,17].contains x.classNumber && x.directReplacementInWindow then
      min gain (x.salePrice-x.replacementCost) else gain

def incomeSiloClub (x : ReserveFor501) : TaxExempt.Bucket :=
  let net := x.earnedOther-(benefitSetAside x+x.set170)
  ⟨net+x.diverted+propertyResale x,x.costOther⟩

def controlledCharge (r : ControlledReceipt) : TaxExempt.Bucket × Nat :=
  if r.maxOwnershipBP ≤ 5000 then (⟨0,0⟩,0) else
  let grandfather := r.beforeContract || r.qualifiedRenewal
  let excess := r.specified-r.price482
  let gross := min r.reductionInNet (if grandfather then excess else r.specified)
  (⟨gross,if gross > 0 then r.connectedCost else 0⟩,if grandfather then 20*max excess r.earlyExcess else 0)

def cleansedSite (s : CleanupSite) :=
  let amounts := if s.electionStillValid then s.electionTotalAndCount.getD (0,0) else (s.eligibleCost,1)
  s.acquiredIn ≤ 2009 && s.unrelatedToBoth && s.notCERCLALiable && s.eligiblePartnershipProof &&
    s.qualifiedBrownfieldOfficial && s.completionCertifiedWithinYear && s.costsScreened &&
    amounts.2 > 0 && amounts.1 > 550000*amounts.2 && 100*amounts.1 > 12*s.cleanFMV*amounts.2

def foreclosureException (s : DistressedProperty) :=
  s.eligibleForeclosureAcquisition && s.timelyNineDesignation && 2*s.markedValue ≤ s.transactionValue &&
    s.soldBeforeThirtyOrExtended && 5*s.improvement ≤ s.netSales

def exclusionForUBIT (q : TaxableModification) (saleException : Bool) :=
  if q.forForeign && !q.usSourceOrConnected then true else
  match q.source with
  | .loanCharges => q.loanNoticeDays ≤ 5 && q.collateralAndSameSecurity
  | .inventory | .partnerships => false
  | .dealer => saleException
  | .licensedCFC => q.insuranceForOrganization
  | .licensedServices => q.religiousLicense1959 && 10*q.unrelatedServiceIncome < q.netServiceIncome
  | .dues => q.qualifiesExclusion && q.annualDues ≤ 207
  | .sCorporation => q.esopEmployerStock
  | _ => q.qualifiesExclusion

def amountForUBIT (q : TaxableModification) (saleException : Bool) : TaxExempt.Bucket :=
  if exclusionForUBIT q saleException then ⟨0,0⟩ else
    ⟨q.gross+(if q.source == .sCorporation then q.excessDistributionsBasis else 0),q.cost⟩

def financialSale514 (s : InstitutionalDebt) :=
  s.distressedForeclosureOrdinary && s.principal ≤ s.unpaidSellerInstitutionDebt &&
      10*s.maximumPV ≤ 3*s.contingentTotal

def realtyDebtExcluded (s : InstitutionalDebt) :=
  let split := s.allocationsSubstantial && s.largestIncomeBP ≤ s.smallestLossBP
  s.holder != .other && ((s.fixedPrice && s.independentRepayment) || financialSale514 s) &&
    !s.relatedSaleToTrust &&
    (!s.leaseToSellerOrSponsor || (s.leasedBP ≤ 2500 && s.leaseCommercial)) &&
    (!s.financingByRelated || s.commerciallyFinanced) &&
    (!s.partnership || s.allPartnersNoUBIT || s.qualified168 || split)

def qualifiesMortgageGift (d : DebtTests) :=
  d.origin == .mortgage && d.heldMonths < 120 &&
    (d.bequestNoPayOrAssumption || (d.mortgageGiftNoPayOrAssumption &&
       d.giftMortgageElapsedMonths > 60 && d.donorElapsedMonths > 60))

def futureUse514 (d : DebtTests) :=
  d.futureLand && d.eligibleStructure && !d.businessLease &&
    d.heldMonths < (if d.church then 180 else 120) &&
   (d.conversionProvedBeforeDeadline || ((d.neighborhood || d.church) && (d.heldMonths < 60 || d.confidenceAfterFive)))

def qualifiesAnnuity514 (d : DebtTests) :=
  d.annuityOnly && d.fixedWithoutBounds && (d.annuityLives == 1 || d.annuityLives == 2) &&
   10*d.annuityValue < 9*d.realtyValue

def hasDebtException (d : DebtTests) :=
  d.excludedUse || d.origin == .excluded || d.inherentInMission || qualifiesMortgageGift d ||
    qualifiesAnnuity514 d || d.federallyInsuredMortgage || futureUse514 d ||
    (d.sbicSBA && d.singleExemptBP ≤ 2500 && d.combinedExemptBP < 5000) ||
    d.institutional.any realtyDebtExcluded

def eventCode13 : EntityIncomeLaw.Event → Nat
   | .ordinary => 0 | .fair .. => 1 | .convention .. => 2 | .hospital .. => 3
   | .bingo .. => 4 | .poleRental .. => 5 | .solicitation .. => 6 | .donorOrMemberLists .. => 7
   | .sponsorship .. => 8 | .debtPlan .. => 9

structure TradeStatement where
  includeAsSeparateFederalTrades : Bool := false
  giftAllowed170 : Nat := 0
  allowedNOLAfterSiloAndLimit : Nat := 0
  filing : Option EntityIncomeLaw.Filing := none
  activity : Option EntityIncomeLaw.Activity := none
  rental : Option EntityIncomeLaw.Proceeds := none
  mortgage : Option TaxExempt.Financed := none
  method : Option DebtTests := none
  club : Option ReserveFor501 := none
  control : Option ControlledReceipt := none
  site : Option CleanupSite := none
  distress : Option DistressedProperty := none
  item : Option TaxableModification := none
  holder : Option (Bool × Nat × Nat) := none
  liquidation : Option (Nat × Nat × Nat) := none
  deriving Repr, FromJson, ToJson

structure TradeTaxReport where
  joint : Option EntityIncomeLaw.TaxOnActivity
  unrelated : Option Bool
  stateUnrelated : Option Bool
  debt : Option TaxExempt.Bucket
  principal : Option Nat
  debtCA : Option TaxExempt.Bucket
  rental : Option TaxExempt.Bucket
  control : Option (TaxExempt.Bucket × Nat)
  membership : Option TaxExempt.Bucket
  siteExcluded : Bool
  recovery : Option (Nat × Nat)
  modified : Option TaxExempt.Bucket
  holderItems : Option TaxExempt.Bucket
  liquidationBasis : Option Nat
  deriving Repr, DecidableEq, ToJson

def fileExemptTrade (x : TradeStatement) : TradeTaxReport :=
  let qualified := x.site.any cleansedSite
  let specialSale := qualified || x.distress.any foreclosureException
  let updated := x.mortgage.map fun d =>
    { d with other514Exception := d.other514Exception || qualified || x.method.any hasDebtException }
  let debt := updated.bind (EntityIncomeLaw.financed false)
  let lease := x.rental.bind (EntityIncomeLaw.lineItem false)
  let controlled := x.control.map controlledCharge
  let club := x.club.map incomeSiloClub
  let adjustment := x.item.map fun q => amountForUBIT q specialSale
  let lookthrough := x.holder.bind fun q => if q.1 then some (TaxExempt.Bucket.mk q.2.1 q.2.2) else none
  let joint := x.filing.bind fun f => do
    let ordinary ← EntityIncomeLaw.computeUBIT f
    let more := if !x.includeAsSeparateFederalTrades then [] else
      debt.toList ++ lease.toList ++ (controlled.map Prod.fst).toList ++ club.toList ++
        adjustment.toList ++ lookthrough.toList
    guard (!x.includeAsSeparateFederalTrades ||
      ((updated.isNone || debt.isSome) && (x.rental.isNone || lease.isSome)))
    let us ← EntityIncomeLaw.totalFrom f.federalLines (ordinary.federal.items ++ more)
    let afterLoss := us.taxable-x.allowedNOLAfterSiloAndLimit
    let gift := if f.fiduciary then x.giftAllowed170 else min x.giftAllowed170 (afterLoss/10)
    let base := afterLoss-gift
    return EntityIncomeLaw.jointAssessment f { us with taxable := base } ordinary.california
  { joint := joint
    unrelated := x.activity.map (EntityIncomeLaw.separateTrade false)
    stateUnrelated := x.activity.map (EntityIncomeLaw.separateTrade true)
    debt := debt
    principal := updated.map (TaxExempt.debtNumerator false)
    debtCA := x.mortgage.bind (EntityIncomeLaw.financed true)
    rental := lease
    control := controlled
    membership := club
    siteExcluded := qualified
    recovery := if qualified then none else x.site.map (fun t => (t.priorExcluded,t.interestDueCents))
    modified := adjustment
    holderItems := lookthrough
    liquidationBasis := x.liquidation.map fun p => p.1+p.2.1+p.2.2 }

def applyFileExemptTrade (x : TradeStatement) := some (fileExemptTrade x)
def trade2025 (same : Bool) : TradeStatement :=
   { filing := some (EntityIncomeLaw.jointUBIT (EntityIncomeLaw.storeItems same)),
     mortgage := some (EntityIncomeLaw.outstanding true), activity := some (EntityIncomeLaw.businessEvent .ordinary),
     includeAsSeparateFederalTrades := true }

theorem separate_business_losses_and_debt :
    ((fileExemptTrade (trade2025 false)).joint.map (fun z => z.federal.taxable)) = some 31816 ∧
    ((fileExemptTrade (trade2025 true)).joint.map (fun z => z.federal.taxable)) = some 25816 := by decide +kernel

theorem ubit_loss_reduces_gift_limit :
    ((fileExemptTrade {trade2025 false with
       allowedNOLAfterSiloAndLimit := 1816, giftAllowed170 := 5000}).joint.map
      (fun z => z.federal.taxable)) = some 27000 := by decide +kernel

def incomeTradeRows (x : TradeStatement) : TradeRows :=
  let v := fileExemptTrade x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let byType (p : PassiveSource) := cashProjection (v.modified.filter (fun _ => x.item.any fun q => q.source == p)) (fun z => z.gross)

  List.flatten
    [[[cashProjection v.joint (fun z => z.federal.taxable)],
      [cashProjection v.joint (fun z => z.federal.taxable)]],
     List.replicate 3 [ok (x.item.any (fun z => z.forForeign && z.usSourceOrConnected))],
     [[cashProjection v.membership (fun z => z.gross)],
      [cashProjection x.club (fun z => z.exemptDues)],
      [cashProjection x.club (fun z => z.set170)],
      [cashProjection x.club (fun z => benefitSetAside z)],
      [cashProjection x.club (fun z => z.diverted)],
      [ok (x.club.any (fun z => z.actsForRecipient))],
      [cashProjection x.club (fun z => propertyResale z)],
      [cashProjection x.club (fun z => z.allowed419)]],
     List.replicate 3 [cashProjection x.club (fun z => z.exceptOldIncome)],
     [[ok (x.club.any (fun z => z.allEmployersExemptFiveYears))],
      [ok (x.club.any (fun z => z.eligiblePostInsurance))]],
     List.replicate 5 [byType .loanCharges],
     [[ok (x.item.any (fun z => z.source == .loanCharges && z.collateralAndSameSecurity))],
      [ok (x.item.any (fun z => z.source == .loanCharges && z.collateralAndSameSecurity))],
      [ok (x.item.any (fun z => z.source == .loanCharges && z.loanNoticeDays ≤ 5))],
      [ok (x.item.any (fun z => z.source == .loanCharges && z.collateralAndSameSecurity))],
      [cashProjection v.joint (fun z => z.federal.afterZeroFloor)],
      [num (v.joint.map (fun z => z.federal.items.length))],
      [cashProjection v.joint (fun z => z.federal.afterZeroFloor)],
      [cashProjection v.joint (fun z => z.federal.afterZeroFloor)],
      [cashProjection v.modified (fun z => z.gross)],
      [byType .dividend],
      [byType .royalty]],
     List.replicate 7 [cashProjection v.rental (fun z => z.gross)],
     [[cashProjection v.rental (fun z => z.costs)],
      [cashProjection v.debt (fun z => z.gross)],
      [byType .excludedGain],
      [byType .inventory],
      [byType .dealer],
      [byType .excludedGain]],
     List.replicate 3 [val v.joint.isSome x.allowedNOLAfterSiloAndLimit],
     [[byType .governmentResearch],
      [byType .institutionalResearch],
      [byType .fundamentalResearch],
      [cashProjection v.joint (fun z => ((z.federal.afterZeroFloor-z.federal.specific-z.federal.taxable-x.allowedNOLAfterSiloAndLimit) : Nat))],
      [cashProjection v.joint (fun z => ((z.federal.afterZeroFloor-z.federal.specific-z.federal.taxable-x.allowedNOLAfterSiloAndLimit) : Nat))]],
     List.replicate 3 [cashProjection v.joint (fun z => z.federal.specific)],
     [[cashProjection v.control (fun z => z.1.gross)],
      [cashProjection x.control (fun z => z.reductionInNet)],
      [cashProjection x.control (fun z => z.reductionInNet)],
      [ok (x.control.any (fun z => z.nonExemptControlled))],
      [ok (x.control.any (fun z => !z.nonExemptControlled))],
      [cashProjection x.control (fun z => z.reductionInNet)],
      [cashProjection x.control (fun z => z.specified)]],
     List.replicate 6 [ok (x.control.any (fun z => z.maxOwnershipBP > 5000))],
     [[cashProjection x.control (fun z => ((z.specified-z.price482) : Nat))],
      [centProjection v.control (fun z => z.2)],
      [cashProjection x.control (fun z => z.earlyExcess)],
      [cashProjection x.control (fun z => ((z.specified-z.price482) : Nat))],
      [ok (x.control.any (fun z => z.beforeContract || z.qualifiedRenewal))],
      [ok (x.control.any (fun z => z.beforeContract))],
      [ok (x.control.any (fun z => z.qualifiedRenewal))],
      [checkIf x.control.isSome "Check modified 318 control and arm's-length adjustments"],
      [traceIf false "Repealed"],
      [byType .licensedServices],
      [ok (x.item.any (fun z => z.religiousLicense1959))],
      [ok (x.item.any (fun z => z.religiousLicense1959))],
      [ok (x.item.any (fun z => 10*z.unrelatedServiceIncome < z.netServiceIncome))],
      [byType .licensedServices],
      [ok (x.distress.any (fun z => foreclosureException z))]],
     List.replicate 3 [ok (x.distress.any (fun z => z.eligibleForeclosureAcquisition))],
     [[ok (x.distress.any (fun z => z.timelyNineDesignation && 2*z.markedValue ≤ z.transactionValue))]],
     List.replicate 3 [ok (x.distress.any (fun z => z.soldBeforeThirtyOrExtended))],
     [[ok (x.distress.any (fun z => 5*z.improvement ≤ z.netSales))]],
     List.replicate 4 [ok (x.distress.any (fun z => z.eligibleForeclosureAcquisition))],
     [[byType .licensedCFC]],
     List.replicate 7 [ok (x.item.any (fun z => z.insuranceForOrganization))],
     [[checkIf x.item.isSome "Verify section 951 and 953 insurance exception"],
      [byType .electricity]],
     List.replicate 3 [ok v.siteExcluded],
     [[ok (x.site.any (fun z => z.unrelatedToBoth))],
      [cashProjection x.site (fun z => z.eligibleCost)]],
     List.replicate 4 [ok (x.site.any (fun z => z.notCERCLALiable))],
     List.replicate 3 [ok (x.site.any (fun z => z.qualifiedBrownfieldOfficial))],
     [[ok v.siteExcluded],
      [ok v.siteExcluded],
      [ok (x.site.any (fun z => z.unrelatedToBoth))]],
     List.replicate 10 [ok (x.site.any (fun z => z.completionCertifiedWithinYear))],
     [[ok (x.site.any (fun z => z.costsScreened))],
      [cashProjection x.site (fun z => z.eligibleCost)]],
     List.replicate 4 [ok (x.site.any (fun z => z.costsScreened))],
     List.replicate 7 [checkIf x.site.isSome "Remove purchase, insurance, prohibited reimbursement and pre-enactment costs"],
     List.replicate 6 [ok (x.site.any (fun z => z.eligiblePartnershipProof))],
     List.replicate 3 [checkIf x.site.isSome "Test continuous ownership and allocations"],
     List.replicate 5 [ok (x.site.any (fun z => z.electionStillValid))],
     [[cashProjection v.recovery (fun z => z.1), centProjection v.recovery (fun z => z.2)]],
     List.replicate 3 [ok (x.site.any (fun z => z.unrelatedToBoth))],
     [[ok (x.site.any (fun z => z.acquiredIn ≤ 2009))],
      [byType .partnerships],
      [byType .partnerships],
      [byType .dues],
      [byType .dues],
      [ok (x.item.any (fun z => z.annualDues ≤ 207))],
      [byType .dues]],
     List.replicate 3 [val (x.item.any fun q => q.source == .dues) 207],
     [[byType .dues]],
     List.replicate 6 [byType .sCorporation],
     [[cashProjection x.item (fun z => z.excessDistributionsBasis)],
      [ok (x.item.any (fun z => z.esopEmployerStock))]]]

def activityTradeRows (x : TradeStatement) : TradeRows :=
  let v := fileExemptTrade x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let event (n : Nat) := traceIf (x.activity.any (fun z => eventCode13 z.event == n)) (if x.activity.any (fun z => EntityIncomeLaw.eventExclusion false z.event) then "Event exception" else "Event exception fails")

  List.flatten
    [[[ok (v.unrelated.any (fun z => z))],
      [ok (x.activity.any (fun z => z.substantiallyAllWorkUnpaid))],
      [ok (x.activity.any (fun z => EntityIncomeLaw.convenienceRule z.convenience))],
      [ok (x.activity.any (fun z => z.salesOfSubstantiallyAllContributedGoods))]],
     List.replicate 3 [ok (x.activity.any (fun z => z.trust681OrExempt401aOr501c17))],
     [[ok (x.activity.any (fun z => z.regularByEntityOrPartnership))],
      [ok (x.activity.any (fun z => z.incomeFromSalesOrServicesOrOtherTrade))],
      [event 1, event 2]],
     List.replicate 7 [event 1],
     List.replicate 4 [event 2],
     List.replicate 4 [event 3],
     List.replicate 9 [event 4],
     [[event 5],
      [event 6, event 7],
      [event 6]],
     List.replicate 3 [event 7],
     List.replicate 3 [event 6],
     List.replicate 3 [pay (x.activity.any (fun t => eventCode13 t.event == 6)) 1360],
     List.replicate 6 [event 6],
     List.replicate 7 [event 8],
     [[checkIf (x.activity.any (fun t => eventCode13 t.event == 8)) "Split qualified and nonqualified portions"],
      [ok (x.activity.any (fun z => EntityIncomeLaw.forcedUnrelated z.event))]]]

def financeTradeRows (x : TradeStatement) : TradeRows :=
  let v := fileExemptTrade x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let bounds := x.method.bind DebtTests.institutional
  let ins (p : InstitutionalDebt → Bool) := ok (bounds.any p)
  let met (h : EligibleHolder) := ins (fun z => z.holder == h)
  let role (k : DebtTrigger) := ok (x.method.any (fun z => z.origin == k))

  List.flatten
    [[[cashProjection v.debt (fun z => z.gross)],
      [cashProjection v.debt (fun z => z.gross)],
      [cashProjection v.debt (fun z => z.costs)],
      [cashProjection x.mortgage (fun z => z.matchingExpensesStraightLine)],
      [cashProjection v.principal (fun z => z)],
      [ok (x.mortgage.any (fun z => z.relatedUseBP ≥ 8500))]],
     List.replicate 3 [ok (x.method.any (fun z => z.excludedUse))],
     [[ok v.siteExcluded],
      [ok (x.method.any (fun z => z.excludedUse))],
      [num (x.mortgage.map (fun z => z.relatedUseBP))],
      [ok (x.method.any (fun z => futureUse514 z))],
      [ok (x.method.any (fun z => futureUse514 z))],
      [ok (x.method.any (fun z => !z.neighborhood))],
      [ok (x.method.any (fun z => z.heldMonths ≥ 60 && !z.confidenceAfterFive))],
      [ok (x.method.any (fun z => z.conversionProvedBeforeDeadline))]],
     List.replicate 3 [ok (x.method.any (fun z => z.eligibleStructure))],
     [[ok (x.method.any (fun z => z.businessLease))],
      [checkIf x.method.isSome "Check claim within one year after close of actual conversion year if limitation otherwise bars"],
      [ok (x.method.any (fun z => z.church))],
      [cashProjection v.principal (fun z => z)],
      [role .present],
      [role .beforeLoan],
      [role .foreseeableLater],
      [role .mortgage],
      [role .mortgage],
      [ok (x.method.any (fun z => qualifiesMortgageGift z))]],
     List.replicate 4 [checkIf x.method.isSome "Check tax and assessment liens before due date"],
     [[checkIf x.method.isSome "Preserve acquisition debt on extensions and refinancing"],
      [ok (x.method.any (fun z => z.inherentInMission))],
      [ok (x.method.any (fun z => qualifiesAnnuity514 z))],
      [ok (x.method.any (fun z => z.annuityOnly && 10*z.annuityValue < 9*z.realtyValue))],
      [ok (x.method.any (fun z => z.annuityLives == 1 || z.annuityLives == 2))]],
     List.replicate 3 [ok (x.method.any (fun z => z.fixedWithoutBounds))],
     [[ok (x.method.any (fun z => hasDebtException z))],
      [ok (x.method.any (fun z => z.federallyInsuredMortgage))]],
     List.replicate 4 [ok (x.method.any (fun z => z.sbicSBA))],
     [[ok (x.method.any (fun z => z.singleExemptBP > 2500))],
      [ok (x.method.any (fun z => z.combinedExemptBP ≥ 5000))],
      [cashProjection x.mortgage (fun z => z.highest12MonthsDisposalDebt.getD z.averageAcquisitionDebt)]],
     List.replicate 4 [checkIf (x.item.any fun q => q.source == .loanCharges) "Include loan income and expense when attributable to financed securities but exclude collateral-return debt"],
     [[ins realtyDebtExcluded],
      [ins realtyDebtExcluded],
      [ins (fun z => !z.fixedPrice)],
      [ins (fun z => !z.independentRepayment)],
      [ins InstitutionalDebt.leaseToSellerOrSponsor]],
     List.replicate 3 [ins InstitutionalDebt.relatedSaleToTrust],
     [[ins InstitutionalDebt.financingByRelated],
      [ins InstitutionalDebt.partnership],
      [ins InstitutionalDebt.allPartnersNoUBIT],
      [ins InstitutionalDebt.qualified168],
      [ins (fun z => z.largestIncomeBP ≤ z.smallestLossBP)],
      [ins InstitutionalDebt.allPartnersNoUBIT],
      [ins (fun z => z.holder != .other)],
      [met .higherEd],
      [met .qualifiedTrust],
      [met .title501c25],
      [met .retirementAccount],
      [ins InstitutionalDebt.partnership],
      [ins (fun z => z.largestIncomeBP ≤ z.smallestLossBP)],
      [ins (fun z => z.largestIncomeBP ≤ z.smallestLossBP)],
      [ins InstitutionalDebt.allocationsSubstantial]],
     List.replicate 4 [checkIf bounds.isSome "Test allocations on prescribed basis excluding 704(c) and approved allocations"],
     [[ok v.holderItems.isSome],
      [cashProjection v.holderItems (fun z => z.gross)],
      [cashProjection v.holderItems (fun z => z.costs)],
      [ok v.holderItems.isSome],
      [ok v.holderItems.isSome],
      [cashProjection v.holderItems (fun z => z.gross)],
      [cashProjection v.holderItems (fun z => z.costs)],
      [ok (x.holder.any (fun z => z.1))],
      [ins (fun z => z.leasedBP ≤ 2500 && z.leaseCommercial)],
      [ins (fun z => z.leasedBP ≤ 2500 && z.leaseCommercial)],
      [ins InstitutionalDebt.commerciallyFinanced],
      [ins financialSale514],
      [ins financialSale514],
      [ins InstitutionalDebt.distressedForeclosureOrdinary],
      [ins (fun z => z.principal ≤ z.unpaidSellerInstitutionDebt)],
      [ins (fun z => 10*z.maximumPV ≤ 3*z.contingentTotal)]],
     List.replicate 8 [ins InstitutionalDebt.distressedForeclosureOrdinary],
     [[cashProjection v.liquidationBasis (fun z => z)],
      [checkIf x.mortgage.isSome "Allocate debt, basis, gross and straight-line deductions to unrelated use"],
      [checkIf x.method.isSome "Test incidental leased personal property with real estate under regulations"],
      [checkIf x.method.isSome "Test incidental leased personal property with real estate under regulations"]]]

def exemptUBITCalcRule (k : String) (x : TradeStatement) : Option (Resolution TradeTaxReport) := do
  guard (["US:512","US:513","US:514"].contains k)
  let r ← applyFileExemptTrade x
  return .onlyWhen true r r

theorem exemptUBITCalc_exact (k : String) (x : TradeStatement) (r : TradeTaxReport) :
    resolve (exemptUBITCalcRule k) x = some r ↔ permits (exemptUBITCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ExemptUBITQuestion where
  | incomeTrade (facts : TradeStatement)
  | activityTrade (facts : TradeStatement)
  | financeTrade (facts : TradeStatement)
  deriving Repr, ToJson, FromJson

def exemptUBITPlan : ExemptUBITQuestion → Plan TradeEffect
  | .incomeTrade x => ⟨"US:512",incomeTradeRows x⟩
  | .activityTrade x => ⟨"US:513",activityTradeRows x⟩
  | .financeTrade x => ⟨"US:514",financeTradeRows x⟩

abbrev exemptUBITRule := readPlan exemptUBITPlan
theorem exemptUBIT_cases (k : String) (x : ExemptUBITQuestion) (v : Judgments TradeEffect) :
    resolve (exemptUBITRule k) x = some v ↔ permits (exemptUBITRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
