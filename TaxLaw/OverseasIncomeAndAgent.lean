import TaxLaw.MarketEntries
import TaxLaw.ElectionContinuityForS
import TaxLaw.ForeignCorporateReturn
import TaxLaw.ForeignSourceAndMortgageInterest
import TaxLaw.InternationalTransport

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive NonConnectedKind where
  | fixed | personal | scholarship | training | social | benefits | timber | contingentIP | discount | interest | dividend | annuity | gaming | shortGain | interestDividend | equivalent | rent | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive InterestFeature where
  | plain | cashFlow | profits | propertyValue | dividend | administrative | timing | nonrecourse | reference | hedge | traded | yield | index | authorized
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ForeignDeposit where
  | none | bank | savings | insurance | central | foreignDividend
  deriving Repr, DecidableEq, ToJson, FromJson

inductive GrantorOfStudy where
  | qualified | nonprofit | government | international | domesticPublic | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive EquivalentKind where
  | lent | swap | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure LoanSecurity where
  owner : International.Lender
  feature : InterestFeature
  related : Bool
  partyIssuerPartner : Bool
  documentationAgent : Bool
  secretaryWaived : Bool
  determinationAgainstCertificate : Bool
  grandfatheredSignedByApr71993 : Bool
  priorIssueBeforeRestriction : Bool
  knowsDefect : Bool
  issue : California.Date
  registeredWithoutStatement : Bool := false
  deriving Repr, ToJson, FromJson

structure FundDividend where
  ricMeets852a : Bool
  reported : Nat
  aggregateReported : Nat
  aggregateAfterDecember : Nat
  shortTermNet : Nat
  longTermLoss : Nat
  shortDiscount : Nat
  registeredInterest : Nat
  issuerRestrictedInterest : Nat
  contingentExcluded : Nat
  deposits : Nat
  interestDividends : Nat
  expenses : Nat
  debtorPortion : Nat
  relatedCFC : Nat
  fiscal : Bool
  afterDecember : Bool
  foreignOwnerStatement : Bool
  countryRestricted : Bool
  prePublication : Bool
  knownByFund : Bool
  realtyException897 : Bool
  deriving Repr, ToJson, FromJson

structure Old8020 where
  satisfiedThrough2010 : Bool
  continuouslyQualified : Bool
  noSubstantialNewLine : Bool
  subsidiariesBoth50 : Bool
  foreignActive : Nat
  gross : Nat
  deriving Repr, ToJson, FromJson

structure DividendSwap where
  kind : EquivalentKind
  validUnder2025PhaseIn : Bool
  issuerTreasuryEquivalent : Bool
  transferredOnOpening : Bool
  transferredOnTermination : Bool
  notReadilyTraded : Bool
  collateral : Bool
  designation : Bool
  grossNotNet : Nat
  authorizedChainReductionCents : Nat
  deriving Repr, ToJson, FromJson

structure IslandCorporation where
  place : International.Possession
  peakBeneficialForeignBp : Nat
  grossThreeYears : Nat
  connectedToUSOrIsland : Nat
  useToForeignNotSubstantial : Bool
  puertoRateIncreaseEffective : Bool
  citizenshipAnd318Certified : Bool
  deriving Repr, ToJson, FromJson

structure DeferredDiscount where
  issueTermDays : Nat
  accruedDuringHolding : Nat
  alreadyTaxed : Nat
  amountPaid : Nat
  ordinaryInterestTaxCents : Nat
  taxExempt : Bool
  sale : Bool
  stripped : Bool
  deriving Repr, ToJson, FromJson

structure PlanPaidAbroad where
  qualifiedPlanAllServicesAbroadOr864b1 : Bool
  comparableForeignTax : Bool
  beneficiaryDeveloping : Bool
  coveredAmericanPercentBP : Nat
  deriving Repr, ToJson, FromJson

def restrictedRateByFeature : InterestFeature → Bool
  | .cashFlow | .profits | .propertyValue | .dividend | .administrative => true
  | _ => false

def portfolioLender (k : LoanSecurity) :=
  let old := k.issue.stamp ≤ 19930407 || k.grandfatheredSignedByApr71993
  { k.owner with
    registeredAndDocumented := (k.owner.registeredAndDocumented && !k.determinationAgainstCertificate) ||
       (k.secretaryWaived && (k.owner.registeredAndDocumented || k.registeredWithoutStatement)),
    forbiddenContingentPayment := !old && (restrictedRateByFeature k.feature || k.owner.forbiddenContingentPayment),
    restrictedCountry := k.owner.restrictedCountry && !k.priorIssueBeforeRestriction }

def loanFree (company agent : Bool) (k : LoanSecurity) :=
  let test := portfolioLender k
  let test := if agent && !k.knowsDefect then
    { test with largestEffectiveShare := ⟨0,1⟩, forbiddenContingentPayment := false }
    else test
  k.issue.valid && International.portfolio test company

def old8020Qualified (q : Old8020) :=
  q.satisfiedThrough2010 && q.continuouslyQualified && q.noSubstantialNewLine && q.gross > 0 &&
    q.foreignActive ≤ q.gross && 5*q.foreignActive ≥ 4*q.gross

def islandFirm (x : IslandCorporation) :=
  x.citizenshipAnd318Certified && x.peakBeneficialForeignBp < 2500 && x.grossThreeYears > 0 &&
    x.connectedToUSOrIsland ≤ x.grossThreeYears &&
    100*x.connectedToUSOrIsland ≥ 65*x.grossThreeYears && x.useToForeignNotSubstantial

def qualifiedAnnuity (q : PlanPaidAbroad) :=
  q.qualifiedPlanAllServicesAbroadOr864b1 &&
    (q.coveredAmericanPercentBP ≥ 9000 || q.comparableForeignTax || q.beneficiaryDeveloping)

def exemptFundPool (shortTerm : Bool) (q : FundDividend) :=
  if shortTerm then q.shortTermNet-q.longTermLoss
  else q.shortDiscount+(q.registeredInterest-q.issuerRestrictedInterest-q.contingentExcluded)+
    q.deposits+q.interestDividends-q.expenses

def correctReport (shortTerm : Bool) (q : FundDividend) : Option Nat := do
  let excess := q.aggregateReported-exemptFundPool shortTerm q
  let laterOnly := q.fiscal && q.aggregateAfterDecember ≥ excess
  let part := if !q.fiscal then q.aggregateReported else
     if q.afterDecember then q.aggregateAfterDecember else q.aggregateReported-q.aggregateAfterDecember
  guard (q.reported ≤ part && q.aggregateAfterDecember ≤ q.aggregateReported)
  if excess == 0 || (laterOnly && !q.afterDecember) then return q.reported
  let denominator := if laterOnly then q.aggregateAfterDecember else q.aggregateReported
  return q.reported-DRD.ratio q.reported denominator excess

def exemptFundReceipt (shortTerm corporation agent : Bool) (days : Nat) (q : FundDividend) :=
  let total := if q.ricMeets852a then (correctReport shortTerm q).getD 0 else 0
  let know := !agent || q.knownByFund
  if shortTerm then
    if q.realtyException897 || (know && !corporation && days ≥ 183) then 0 else total
  else if !q.foreignOwnerStatement || (q.countryRestricted && !q.prePublication) then 0
  else if !know then total else total-q.debtorPortion-(if corporation then q.relatedCFC else 0)

def isEquivalent (q : DividendSwap) :=
  q.kind == .lent || (q.kind == .other && q.issuerTreasuryEquivalent) ||
    (q.kind == .swap && q.validUnder2025PhaseIn)

def taxableDiscount (q : DeferredDiscount) :=
  if q.issueTermDays ≤ 183 || q.taxExempt then 0 else q.accruedDuringHolding-q.alreadyTaxed

def taxOnPayment (q : DeferredDiscount) (tax : Nat) :=
  if q.sale then tax else min tax (100*q.amountPaid-q.ordinaryInterestTaxCents)

structure SourceCharge where
  payee : Withheld.Recipient
  item : NonConnectedKind
  grossItem : Nat
  usSource : Bool := true
  effectiveConnection : Bool := false
  validCertificate : Bool := false
  treatyTaxRateBP : Option Nat := none
  agentTreatyBP : Option Nat := none
  waiver : Bool := false
  cfc : Bool := false
  legacyDebtContract : Bool := false
  specialOrganizationSubject : Bool := false
  temporaryStudentVisa : Bool := false
  studies : GrantorOfStudy := .other
  wager871j : Bool := false
  usDays : Nat := 0
  additionalNonECIGain : Nat := 0
  correspondingCurrentLoss : Nat := 0
  connectedOrdinaryBeforeItem : Int := 0
  domesticRentElection : Option EnterpriseLaw.Election := none
  deposit : ForeignDeposit := .none
  principalPaidIfGainUnknown : Option Nat := none
  receiptTaxSatisfied : Bool := false
  actuallyHeldCents : Nat := 0
  agentInterestAndAdditionsCents : Nat := 0
  lender : Option LoanSecurity := none
  discount : Option DeferredDiscount := none
  fund : Option FundDividend := none
  grandfatheredCompany : Option Old8020 := none
  equivalent : Option DividendSwap := none
  annuity : Option PlanPaidAbroad := none
  possession : Option IslandCorporation := none
  firm : Option EnterpriseLaw.ForeignFirm := none
  carrier : Option NonDomestic.Traffic := none
  transport : Option International.SeaReceipt := none
  deriving Repr, ToJson, FromJson

def aCompany : Withheld.Recipient → Bool
  | .foreignCompany | .possession881bException | .puertoRicoEligibleDividend => true
  | _ => false

def eligibleIslander (x : SourceCharge) : Withheld.Recipient :=
  if !aCompany x.payee then x.payee else
  match x.possession with
  | none => x.payee
  | some q =>
    if !islandFirm q then .foreignCompany
    else if q.place != .puertoRico then .possession881bException
    else if !q.puertoRateIncreaseEffective &&
       [.dividend,.interestDividend,.shortGain,.equivalent].contains x.item
      then .puertoRicoEligibleDividend else .foreignCompany

def taxableStudy (x : SourceCharge) :=
  x.item == .scholarship && x.studies != .other && x.temporaryStudentVisa && x.payee == .nonresidentIndividual

def paymentFromUS (x : SourceCharge) :=
  if x.item == .equivalent then x.equivalent.any isEquivalent else x.usSource

def grossForSource (x : SourceCharge) :=
  if x.item == .equivalent then (x.equivalent.map DividendSwap.grossNotNet).getD 0
  else if x.item == .discount then (x.discount.map taxableDiscount).getD 0 else x.grossItem

def exemptNEC (x : SourceCharge) (agent : Bool) : Nat :=
  let gross := grossForSource x
  let company := aCompany x.payee
  let note := x.item == .interest || x.item == .discount
  let share := x.item == .dividend
  if eligibleIslander x == .possession881bException then gross
  else if x.item == .social then gross - International.fdapBasis false x.usDays gross .socialBenefit
  else if (note && x.lender.any (loanFree company agent)) ||
          ((note && [.bank,.savings,.insurance].contains x.deposit) ||
           (share && x.deposit == .foreignDividend) || x.deposit == .central) ||
          (!company && x.item == .annuity && x.annuity.any qualifiedAnnuity) ||
          (!company && x.item == .gaming && x.wager871j) then gross
  else if x.item == .shortGain || x.item == .interestDividend then
    min gross ((x.fund.map (exemptFundReceipt (x.item == .shortGain) company agent x.usDays)).getD 0)
  else if note || share then
    ((x.grandfatheredCompany.filter old8020Qualified).map
      (fun z => DRD.ratio z.foreignActive z.gross gross)).getD 0
  else 0

def forWithholding (x : SourceCharge) (connected : Bool) : Withheld.Payment :=
  let kind : Withheld.Kind :=
    if taxableStudy x then .eligibleVisaScholarship
    else if x.item == .training then .trainedPerDiem
    else if x.item == .personal then .personalServices
    else if x.item == .other then .none else .otherEnumerated
  let amount := if connected then grossForSource x else grossForSource x - exemptNEC x true
  let maxBase := if x.item == .timber || x.item == .contingentIP then
    x.principalPaidIfGainUnknown.getD amount else amount
  let ceiling := if x.item == .interest && x.legacyDebtContract then 2750 else 3000
  ⟨eligibleIslander x,kind,paymentFromUS x,maxBase,x.validCertificate && connected,x.waiver,
    x.specialOrganizationSubject,some (min ceiling (x.agentTreatyBP.getD 3000))⟩

def carrierKind : NonDomestic.Traffic → Nat
  | .shipOrAircraft _ => 1
  | .railroad .. => 2
  | .satellite .. => 3

def carrierDetails : NonDomestic.Traffic → Option NonDomestic.Vessel
  | .shipOrAircraft x => some x
  | _ => none

structure PaymentAccounts where
  appliesTo : Withheld.Recipient
  connectedItem : Nat
  connected : Bool
  passiveSubject : Nat
  capitalBase : Nat
  passiveCents : Nat
  capitalCents : Nat
  connectedIndividualTax : Nat
  subjectForCollection : Nat
  withholdingBP : Nat
  dueCents : Nat
  agentPrincipal : Nat
  agentAdditions : Nat
  company : Option EnterpriseLaw.Overseas
  regulatedIndustryExemption : Option Nat
  transportECIAndCents : Option (Nat × Nat)
  personalBalanceCents : Option Int
  deriving Repr, ToJson, DecidableEq

def overseasReceipts (x : SourceCharge) : PaymentAccounts :=
  let payee := eligibleIslander x
  let person := payee == .nonresidentIndividual
  let source := paymentFromUS x
  let connected := x.effectiveConnection ||
    (source && (taxableStudy x || (x.item == .rent && x.domesticRentElection.any (fun e => EnterpriseLaw.chosen e true))))
  let gross := grossForSource x
  let eci := if connected then gross else 0
  let passive := if source && !connected && x.item != .other then gross - exemptNEC x false else 0
  let ordinaryRate := min (if payee == .puertoRicoEligibleDividend then 1000 else 3000)
    (x.treatyTaxRateBP.getD 3000)
  let cap (n : Nat) := if x.item == .discount then (x.discount.map (fun q => taxOnPayment q n)).getD 0 else n
  let tax := if person || aCompany payee then cap (Withheld.cents passive ordinaryRate) else 0
  let capital := if person then International.capitalBasis x.usDays x.additionalNonECIGain x.correspondingCurrentLoss else 0
  let charge := forWithholding x connected
  let priorChain := if x.item == .equivalent then (x.equivalent.map DividendSwap.authorizedChainReductionCents).getD 0 else 0
  let withheld := cap (Withheld.chapterThree charge) - priorChain
  let principal := withheld-x.actuallyHeldCents
  let carrier := x.carrier.bind CompanyGroupLaw.trafficAmount
  let sailing := x.transport.map International.specialTransport
  let moved := sailing.getD (0,0)
  let company := x.firm.bind fun f =>
    let amount := f.base.connectedBeforeElectionAndInterest+eci+moved.1
    let base := { f.base with connectedBeforeElectionAndInterest := amount,
                              engagedInUSTradeOrTreatedAsSuch := f.base.engagedInUSTradeOrTreatedAsSuch || eci+moved.1>0 }
    (EnterpriseLaw.section882 { f with base := base }).join
  let taxable := (x.connectedOrdinaryBeforeItem + eci + moved.1).toNat
  let line := if person && taxable > 0 then (TaxCode.Individual.C.line16Tax .single taxable).toNat else 0
  let balance := if person then some ((100*line+tax+30*capital+moved.2 : Nat) - (x.actuallyHeldCents : Int)) else none
  ⟨payee,eci,connected,passive,capital,tax,30*capital,line,charge.amountSubjectDollars,
    Withheld.thirdRate charge,withheld,if x.receiptTaxSatisfied then 0 else principal,
    if principal > 0 then x.agentInterestAndAdditionsCents else 0,company,carrier,sailing,balance⟩

def checkedReceipts (x : SourceCharge) : Option PaymentAccounts := do
  guard (x.usDays ≤ 365 && (x.item != .discount || x.discount.isSome) &&
     x.lender.all (fun q => q.owner.largestEffectiveShare.valid && q.issue.valid) &&
     x.fund.all (fun q => q.reported ≤ x.grossItem && (correctReport (x.item == .shortGain) q).isSome) &&
     (x.item != .equivalent || x.equivalent.isSome) &&
     (!(x.item == .interestDividend || x.item == .shortGain) || x.fund.isSome))
  return overseasReceipts x

def debtOwnerCharge (ownsBP : Nat) (knows : Bool) : SourceCharge :=
  let lender : International.Lender := ⟨true,false,⟨ownsBP,10000⟩,false,false,false⟩
  { payee := .nonresidentIndividual, item := .interest, grossItem := 32000,
    lender := some ⟨lender,.plain,false,false,false,false,false,false,false,knows,⟨2023,2,18⟩,false⟩ }

def satisfiedNRA : SourceCharge := { debtOwnerCharge 1000 true with
  receiptTaxSatisfied := true, agentInterestAndAdditionsCents := 4500 }

def foundationCharge : SourceCharge :=
  { payee := .foundation4948a, item := .dividend, specialOrganizationSubject := true, grossItem := 80000 }

def foreignCompanyCharge : SourceCharge :=
  let assets : EnterpriseLaw.ForeignAssets := ⟨⟨.revoked 5,.elect,true,false⟩,20000,0,false,false⟩
  let company : EnterpriseLaw.ForeignFirm :=
    ⟨⟨true,true,80000,assets,32000,50000,true⟩,⟨true,12000,500,4000,700,300,0,0,0⟩,true,true,true⟩
  { debtOwnerCharge 1000 true with
    payee := .foreignCompany, firm := some company, transport := some ⟨2500,false,false,false,false,false⟩,
    carrier := some (.railroad true true 90 800) }

theorem known_ownership_changes_collection :
    (overseasReceipts (debtOwnerCharge 999 true)).passiveCents = 0 ∧
    (overseasReceipts (debtOwnerCharge 1000 false)).passiveCents = 960000 ∧
    (overseasReceipts (debtOwnerCharge 1000 false)).dueCents = 0 ∧
    (overseasReceipts (debtOwnerCharge 1000 true)).dueCents = 960000 := by decide +kernel

theorem later_payment_preserves_interest :
    (overseasReceipts satisfiedNRA).agentPrincipal = 0 ∧
    (overseasReceipts satisfiedNRA).agentAdditions = 4500 := by decide +kernel

def foreignIndividualChargeRows (x : SourceCharge) : TradeRows :=
  let v := overseasReceipts x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let kind := x.item
  let person := v.appliesTo == .nonresidentIndividual
  let tax (b : Bool) := pay (b && !v.connected) v.passiveCents
  let exempt (b : Bool) := val (b && !v.connected) (exemptNEC x false)
  let hold (b : Bool) := pay b v.dueCents
  let study := taxableStudy x
  let oid := kind == .discount
  let sale := x.discount.any DeferredDiscount.sale
  let social := kind == .social
  let rental := kind == .rent
  let largeShare := x.lender.any (fun z => 10*z.owner.largestEffectiveShare.owned ≥ z.owner.largestEffectiveShare.total)
  let partnership := x.lender.any LoanSecurity.partyIssuerPartner
  let feature (k : InterestFeature) := ok (x.lender.any (fun z => z.feature == k))
  let deposit := x.deposit != .none
  let bank (k : ForeignDeposit) := exempt (x.deposit == k)
  let old := x.grandfatheredCompany.any old8020Qualified
  let related := kind == .interestDividend
  let short := kind == .shortGain
  let ric (b : Bool) (f : FundDividend → Nat) := val (b && x.fund.isSome) ((x.fund.map f).getD 0)
  let corrected (b : Bool) := ric b (fun q => (correctReport short q).getD 0)
  let excess (b : Bool) := ric b (fun q => q.reported-(correctReport short q).getD 0)
  let swap := x.equivalent.any isEquivalent

  List.flatten
    [[[tax person],
      [tax (person && kind == .fixed)],
      [tax (person && kind == .timber)],
      [tax oid],
      [tax (oid && sale)],
      [tax (oid && !sale)],
      [tax (kind == .contingentIP)],
      [val (person && !v.connected) v.passiveSubject],
      [pay (person && x.usDays ≥ 183) v.capitalCents]],
     List.replicate 3 [val social v.passiveSubject],
     [[val person v.connectedIndividualTax],
      [val person v.connectedItem],
      [val study v.connectedItem]],
     List.replicate 4 [val (rental && v.connected) v.connectedItem],
     [[ok (x.domesticRentElection.any (fun z => EnterpriseLaw.waitOver z))],
      [ok (x.domesticRentElection.any (fun z => z.mannerAndTimePrescribed))],
      [traceIf true "Former subsection (e) repealed"],
      [ok (x.annuity.any (fun z => qualifiedAnnuity z))]],
     List.replicate 3 [ok (x.annuity.any (fun z => z.qualifiedPlanAllServicesAbroadOr864b1))],
     [[ok (x.annuity.any (fun z => z.coveredAmericanPercentBP ≥ 9000))],
      [ok (x.annuity.any (fun z => z.comparableForeignTax || z.beneficiaryDeveloping))],
      [ok (x.annuity.any (fun z => z.comparableForeignTax))],
      [ok (x.annuity.any (fun z => z.beneficiaryDeveloping))],
      [val oid (grossForSource x)],
      [val oid (grossForSource x)],
      [ok (x.discount.any (fun z => z.issueTermDays ≤ 183))],
      [ok (x.discount.any (fun z => z.issueTermDays ≤ 183))],
      [ok (x.discount.any (fun z => z.taxExempt))],
      [val oid (grossForSource x)],
      [ok (oid && x.usSource)],
      [ok (x.discount.any (fun z => z.stripped))]],
     List.replicate 4 [ok (x.lender.any (fun z => loanFree false false z))],
     [[ok (x.lender.any (fun z => z.owner.registeredAndDocumented || z.registeredWithoutStatement))],
      [ok (x.lender.any (fun z => z.owner.registeredAndDocumented || z.registeredWithoutStatement))],
      [ok (x.lender.any (fun z => z.owner.registeredAndDocumented && !z.secretaryWaived))],
      [ok (x.lender.any (fun z => z.secretaryWaived))]],
     List.replicate 3 [ok largeShare],
     [[ok (largeShare && !partnership)],
      [ok (largeShare && partnership)]],
     List.replicate 7 [fractionProjection x.lender (fun z => ((z.owner.largestEffectiveShare.owned : Int),z.owner.largestEffectiveShare.total))],
     List.replicate 3 [ok (x.lender.any (fun z => (portfolioLender z).forbiddenContingentPayment))],
     [[feature .cashFlow],
      [feature .profits],
      [feature .propertyValue],
      [feature .dividend],
      [feature .administrative],
      [ok (x.lender.any (fun z => z.related))],
      [ok (x.lender.any (fun z => !restrictedRateByFeature z.feature))],
      [feature .timing],
      [feature .nonrecourse],
      [feature .reference],
      [feature .hedge],
      [ok (x.lender.any (fun z => [.traded,.yield,.index].contains z.feature))],
      [feature .traded],
      [feature .yield],
      [feature .index],
      [feature .authorized],
      [ok (x.lender.any (fun z => z.issue.stamp ≤ 19930407))],
      [ok (x.lender.any (fun z => z.issue.stamp ≤ 19930407))],
      [ok (x.lender.any (fun z => z.grandfatheredSignedByApr71993))],
      [ok (x.lender.any (fun z => (portfolioLender z).registeredAndDocumented))],
      [ok (x.lender.any (fun z => !z.documentationAgent))],
      [ok (x.lender.any (fun z => z.documentationAgent))],
      [ok (x.lender.any (fun z => z.determinationAgainstCertificate))]],
     List.replicate 3 [ok (x.lender.any (fun z => (portfolioLender z).restrictedCountry))],
     [[ok (x.lender.any (fun z => z.priorIssueBeforeRestriction))],
      [ok (x.lender.any (fun z => z.owner.registeredAndDocumented || z.registeredWithoutStatement))]],
     List.replicate 3 [exempt deposit],
     [[exempt old],
      [exempt (old && kind == .dividend)],
      [exempt (old && kind == .interest)],
      [exempt (x.deposit == .central)],
      [exempt (x.deposit == .foreignDividend)],
      [exempt deposit],
      [bank .bank],
      [bank .savings],
      [bank .insurance],
      [exempt (kind == .gaming && x.wager871j)],
      [exempt related],
      [tax related],
      [cashProjection x.fund (fun z => z.debtorPortion)],
      [ok (x.fund.any (fun z => z.foreignOwnerStatement))],
      [ok (x.fund.any (fun z => z.countryRestricted))],
      [ok (x.fund.any (fun z => z.prePublication))]],
     List.replicate 3 [corrected related],
     [[ric related FundDividend.reported],
      [excess related],
      [excess related],
      [ric related FundDividend.aggregateAfterDecember],
      [ok related],
      [ric related FundDividend.reported],
      [excess related],
      [ric related FundDividend.aggregateReported],
      [ric related FundDividend.aggregateAfterDecember],
      [ric related (exemptFundPool false)],
      [ric related (exemptFundPool false)],
      [ric related FundDividend.shortDiscount],
      [ric related FundDividend.registeredInterest],
      [ric related FundDividend.issuerRestrictedInterest],
      [ric related FundDividend.contingentExcluded],
      [ric related FundDividend.deposits],
      [ric related FundDividend.interestDividends],
      [ok (related && largeShare)],
      [exempt short],
      [tax (short && person && x.usDays ≥ 183)]],
     List.replicate 3 [corrected short],
     [[ric short FundDividend.reported],
      [excess short],
      [excess short],
      [ric short FundDividend.aggregateAfterDecember],
      [ok short],
      [ric short FundDividend.reported],
      [excess short],
      [ric short FundDividend.aggregateReported],
      [ric short FundDividend.aggregateAfterDecember],
      [ric short (exemptFundPool true)]],
     List.replicate 3 [tax (short && x.fund.any FundDividend.realtyException897)],
     [[ok old],
      [ok old],
      [ok (x.grandfatheredCompany.any (fun z => z.satisfiedThrough2010))],
      [ok (x.grandfatheredCompany.any (fun z => z.continuouslyQualified))],
      [ok (x.grandfatheredCompany.any (fun z => z.noSubstantialNewLine))],
      [ok (x.grandfatheredCompany.any (fun z => 5*z.foreignActive ≥ 4*z.gross))]],
     List.replicate 3 [cashProjection x.grandfatheredCompany (fun z => z.foreignActive)],
     [[cashProjection x.grandfatheredCompany (fun z => z.gross)]],
     List.replicate 6 [traceIf old "Pre-2011 transition tests required for continuous qualification"],
     [[fractionProjection x.grandfatheredCompany (fun z => ((z.foreignActive : Int),z.gross))],
      [cashProjection x.grandfatheredCompany (fun z => z.foreignActive)],
      [cashProjection x.grandfatheredCompany (fun z => z.gross)]],
     List.replicate 3 [ok (x.grandfatheredCompany.any (fun z => z.subsidiariesBoth50))],
     [[traceIf x.grandfatheredCompany.isSome "Check aggregation rules"],
      [tax swap],
      [tax swap],
      [ok (x.equivalent.any (fun z => z.kind == .lent))],
      [ok (x.equivalent.any (fun z => z.kind == .swap && z.validUnder2025PhaseIn))],
      [ok (x.equivalent.any (fun z => z.issuerTreasuryEquivalent))],
      [ok (x.equivalent.any (fun z => z.kind == .swap && z.validUnder2025PhaseIn))],
      [ok (x.equivalent.any (fun z => z.kind == .swap && z.validUnder2025PhaseIn))],
      [ok (x.equivalent.any (fun z => z.transferredOnOpening))],
      [ok (x.equivalent.any (fun z => z.transferredOnTermination))],
      [ok (x.equivalent.any (fun z => z.notReadilyTraded))],
      [ok (x.equivalent.any (fun z => z.collateral))],
      [ok (x.equivalent.any (fun z => z.designation))],
      [ok (x.equivalent.any (fun z => z.validUnder2025PhaseIn))]],
     List.replicate 4 [traceIf x.equivalent.isSome "Match the underlying US dividend and both parties"],
     [[cashProjection x.equivalent (fun z => z.grossNotNet)],
      [centProjection x.equivalent (fun z => z.authorizedChainReductionCents)],
      [hold swap],
      [traceIf person "Section 402(e)(2)"],
      [traceIf person "Section 877"],
      [traceIf person "Section 891"],
      [traceIf person "Section 896"],
      [traceIf person "Section 1441"],
      [traceIf person "Section 6013(g) and (h)"],
      [traceIf person "Section 897"]]]

def foreignEntityChargeRows (x : SourceCharge) : TradeRows :=
  let v := overseasReceipts x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let kind := x.item
  let firm := aCompany v.appliesTo
  let tax (b : Bool) := pay (b && !v.connected) v.passiveCents
  let exempt (b : Bool) := val (b && !v.connected) (exemptNEC x false)
  let oid := kind == .discount
  let sale := x.discount.any DeferredDiscount.sale
  let largeShare := x.lender.any (fun z => 10*z.owner.largestEffectiveShare.owned ≥ z.owner.largestEffectiveShare.total)
  let deposit := x.deposit != .none
  let old := x.grandfatheredCompany.any old8020Qualified
  let related := kind == .interestDividend
  let short := kind == .shortGain
  let possession := v.appliesTo == .possession881bException
  let puerto := v.appliesTo == .puertoRicoEligibleDividend

  List.flatten
    [[[tax firm],
      [tax firm],
      [tax (firm && kind == .timber)],
      [tax (firm && oid)],
      [tax (firm && oid && sale)],
      [tax (firm && oid && !sale)],
      [tax (firm && kind == .contingentIP)],
      [val (firm && !v.connected) v.passiveSubject],
      [ok possession],
      [ok (x.possession.any (fun z => z.peakBeneficialForeignBp < 2500))],
      [ok (x.possession.any (fun z => z.connectedToUSOrIsland*100 ≥ z.grossThreeYears*65))],
      [ok (x.possession.any (fun z => z.useToForeignNotSubstantial))]],
     List.replicate 4 [tax puerto],
     [[ok (x.possession.any (fun z => z.puertoRateIncreaseEffective))]],
     List.replicate 4 [ok (x.possession.any (fun z => z.citizenshipAnd318Certified))],
     List.replicate 4 [ok (x.lender.any (fun z => loanFree true false z))],
     List.replicate 3 [ok (x.lender.any (fun z => (portfolioLender z).registeredAndDocumented))],
     [[ok (x.lender.any (fun z => z.secretaryWaived))],
      [ok (x.lender.any (fun z => !loanFree true false z))],
      [ok (x.lender.any (fun z => z.owner.institutionOrdinaryLoanNotFederal))],
      [ok largeShare],
      [ok (x.lender.any (fun z => z.owner.cfcReceivedFromRelatedPerson))],
      [ok (x.lender.any (fun z => (portfolioLender z).forbiddenContingentPayment))]],
     List.replicate 5 [traceIf (firm && x.cfc && (related || x.lender.any (loanFree true false))) "Listed Subpart F exceptions unavailable"],
     [[ok (x.lender.any (fun z => (portfolioLender z).restrictedCountry))],
      [ok (x.lender.any (fun z => (portfolioLender z).registeredAndDocumented))],
      [exempt (firm && (deposit || old))],
      [exempt (related && firm)],
      [tax (related && firm)],
      [tax (related && firm)],
      [cashProjection x.fund (fun z => z.relatedCFC)],
      [traceIf (firm && x.cfc && (related || x.lender.any (loanFree true false))) "Listed Subpart F exceptions unavailable"],
      [exempt (firm && short)],
      [traceIf firm "Section 891"]]]

def connectedEntityChargeRows (x : SourceCharge) : TradeRows :=
  let v := overseasReceipts x
  let ok (b : Bool) := traceIf b "Applicable"
  let firm := aCompany v.appliesTo
  let ordinary := v.company.bind EnterpriseLaw.Overseas.ordinary

  List.flatten
    [[[centProjection ordinary EnterpriseLaw.RegularBase.regularBeforeCreditsCents],
      [cashProjection ordinary (fun z => z.taxable)],
      [traceIf firm "Apply real property rule under section 897"],
      [cashProjection v.company (fun z => z.incomes.grossDefaultRuleB)],
      [cashProjection v.company (fun z => z.incomes.grossDefaultRuleB)],
      [cashProjection (v.company.bind (fun z => z.incomes.grossFor11Or55Or59A)) (fun n => n)],
      [cashProjection ordinary (fun z => z.deductionsAvailableAgainstConnected)],
      [cashProjection x.firm (fun z => z.benefits.allowable170RegardlessOfConnection)],
      [cashProjection v.company (fun z => z.creditsPassing882cOnly)],
      [cashProjection x.firm (fun z => z.benefits.allowableUnder906)],
      [cashProjection x.firm (fun z => z.benefits.foreign901DisallowedBy906)]],
     List.replicate 3 [cashProjection x.firm (fun z => z.base.assets.otherwiseNonECIUnitedStatesRealty)],
     [[ok (v.company.any (fun z => z.incomes.electionEffective))],
      [ok (v.company.any (fun z => z.incomes.electionEffective))]],
     List.replicate 3 [ok (x.firm.any (fun z => EnterpriseLaw.reservedInterest z.base.assets))],
     [[ok (v.company.any (fun z => z.agentMustFile))]]]

def nonresidentCarrierRows (x : SourceCharge) : TradeRows :=
  let v := overseasReceipts x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let carrier (k : Nat) := val (x.carrier.any (fun z => carrierKind z == k)) (v.regulatedIndustryExemption.getD 0)
  let vessel := x.carrier.bind carrierDetails

  [[cashProjection v.regulatedIndustryExemption (fun z => z)],
   [carrier 1],
   [carrier 1],
   [carrier 2],
   [ok (vessel.any NonDomestic.Vessel.homeReciprocity)],
   [ok (vessel.any NonDomestic.Vessel.homeReciprocity)],
   [carrier 3],
   [ok (vessel.any (fun z => z.otherIndividualOwnershipByValueBP ≥ 5000))],
   [ok (vessel.any NonDomestic.Vessel.cfcAndRegulatoryOwnershipTest)],
   [ok (vessel.any NonDomestic.Vessel.primarilyRegularlyTradedQualifyingMarket)],
   [ok (vessel.any NonDomestic.Vessel.primarilyRegularlyTradedQualifyingMarket)],
   [num (vessel.map NonDomestic.Vessel.otherIndividualOwnershipByValueBP)]]

def foreignIncomeCrossRows (x : SourceCharge) : TradeRows :=
  let v := overseasReceipts x
  let firm := aCompany v.appliesTo

  [[traceIf firm "Section 842"],
   [traceIf firm "Section 864(b)"],
   [traceIf firm "Section 896"],
   [traceIf firm "Section 906"],
   [traceIf firm "Section 1442"]]

def transportCentsRows (x : SourceCharge) : TradeRows :=
  let v := overseasReceipts x
  let ok (b : Bool) := traceIf b "Applicable"

  [[centProjection v.transportECIAndCents (fun z => z.2)],
   [cashProjection x.transport (fun z => z.usHalf863c2)],
   [cashProjection v.transportECIAndCents (fun z => z.1)],
   [ok (x.transport.any (fun z => z.possessionTaxed))],
   [ok (x.transport.any (fun z => z.otherwiseConnected))],
   [ok (x.transport.any (fun z => z.fixedOfficeInvolved))],
   [ok (x.transport.any (fun z => z.regularRoutesOrLeaseAttribution))],
   [centProjection v.transportECIAndCents (fun z => z.2)]]

def sourceCollectionRows (x : SourceCharge) : TradeRows :=
  let v := overseasReceipts x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let kind := x.item
  let person := v.appliesTo == .nonresidentIndividual
  let ordinaryPerson := person || v.appliesTo == .foreignPartnership
  let hold (b : Bool) := pay b v.dueCents
  let study := taxableStudy x
  let grant (k : GrantorOfStudy) := hold (study && x.studies == k)
  let oid := kind == .discount
  let social := kind == .social
  let deposit := x.deposit != .none
  let old := x.grandfatheredCompany.any old8020Qualified
  let related := kind == .interestDividend
  let short := kind == .shortGain

  [[hold ordinaryPerson],
   [val ordinaryPerson v.subjectForCollection],
   [grant .qualified],
   [hold (study && x.studies != .qualified)],
   [grant .nonprofit],
   [grant .government],
   [grant .international],
   [grant .domesticPublic],
   [hold study],
   [hold (v.connected && kind != .personal)],
   [ok x.waiver],
   [countIf x.legacyDebtContract v.withholdingBP],
   [hold (kind == .personal)],
   [hold (x.principalPaidIfGainUnknown.isSome && (kind == .timber || kind == .contingentIP))],
   [hold (kind == .training)],
   [hold (kind == .annuity)],
   [hold oid],
   [hold x.lender.isSome],
   [hold (deposit || old)],
   [hold (kind == .gaming && x.wager871j)],
   [hold (related || short)],
   [ok (x.fund.any (fun z => z.knownByFund))],
   [hold (x.waiver && x.payee == .foreignPartnership)],
   [traceIf person "Includes alien residents of Puerto Rico"],
   [traceIf x.usSource "Section 638"],
   [hold social]]

def corporateCollectionRows (x : SourceCharge) : TradeRows :=
  let v := overseasReceipts x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let firm := aCompany v.appliesTo
  let hold (b : Bool) := pay b v.dueCents
  let possession := v.appliesTo == .possession881bException
  let puerto := v.appliesTo == .puertoRicoEligibleDividend

  List.flatten
    [[[hold firm],
      [hold (firm && x.waiver)],
      [hold possession]],
     List.replicate 4 [hold puerto],
     [[ok (x.possession.any (fun z => z.puertoRateIncreaseEffective))]]]

def organizationalCollectionRows (x : SourceCharge) : TradeRows :=
  let v := overseasReceipts x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let hold (b : Bool) := pay b v.dueCents

  [[hold (x.payee == .exemptSubject511)],
   [hold (x.payee == .foundation4948a)]]

def oneTaxCollectionRows (x : SourceCharge) : TradeRows :=
  let v := overseasReceipts x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let missed := v.dueCents > x.actuallyHeldCents

  [[pay missed (v.dueCents-x.actuallyHeldCents)],
   [pay missed (v.dueCents-x.actuallyHeldCents)],
   [ok (missed && x.receiptTaxSatisfied)],
   [pay missed v.agentPrincipal, pay missed v.agentAdditions]]

def foreignIncomeAgentCalcRule (k : String) (x : SourceCharge) : Option (Resolution PaymentAccounts) := do
  guard (["US:871","US:881","US:882","US:883","US:885","US:887","US:1441","US:1442","US:1443","US:1463"].contains k)
  let r ← checkedReceipts x
  return .onlyWhen true r r

theorem foreignIncomeAgentCalc_exact (k : String) (x : SourceCharge) (r : PaymentAccounts) :
    resolve (foreignIncomeAgentCalcRule k) x = some r ↔ permits (foreignIncomeAgentCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ForeignIncomeAgentQuestion where
  | foreignIndividualCharge (facts : SourceCharge)
  | foreignEntityCharge (facts : SourceCharge)
  | connectedEntityCharge (facts : SourceCharge)
  | nonresidentCarrier (facts : SourceCharge)
  | foreignIncomeCross (facts : SourceCharge)
  | transportCents (facts : SourceCharge)
  | sourceCollection (facts : SourceCharge)
  | corporateCollection (facts : SourceCharge)
  | organizationalCollection (facts : SourceCharge)
  | oneTaxCollection (facts : SourceCharge)
  deriving Repr, ToJson, FromJson

def foreignIncomeAgentPlan : ForeignIncomeAgentQuestion → Plan TradeEffect
  | .foreignIndividualCharge x => ⟨"US:871",foreignIndividualChargeRows x⟩
  | .foreignEntityCharge x => ⟨"US:881",foreignEntityChargeRows x⟩
  | .connectedEntityCharge x => ⟨"US:882",connectedEntityChargeRows x⟩
  | .nonresidentCarrier x => ⟨"US:883",nonresidentCarrierRows x⟩
  | .foreignIncomeCross x => ⟨"US:885",foreignIncomeCrossRows x⟩
  | .transportCents x => ⟨"US:887",transportCentsRows x⟩
  | .sourceCollection x => ⟨"US:1441",sourceCollectionRows x⟩
  | .corporateCollection x => ⟨"US:1442",corporateCollectionRows x⟩
  | .organizationalCollection x => ⟨"US:1443",organizationalCollectionRows x⟩
  | .oneTaxCollection x => ⟨"US:1463",oneTaxCollectionRows x⟩

abbrev foreignIncomeAgentRule := readPlan foreignIncomeAgentPlan
theorem foreignIncomeAgent_cases (k : String) (x : ForeignIncomeAgentQuestion) (v : Judgments TradeEffect) :
    resolve (foreignIncomeAgentRule k) x = some v ↔ permits (foreignIncomeAgentRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
