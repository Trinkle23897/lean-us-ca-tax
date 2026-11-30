import TaxLaw.MarketEntries
import TaxLaw.ProducerAndMutualExemptions
import TaxLaw.Patronage
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive CoopKind where
  | patronage | perUnit | nonpatronFarm | capitalDividend
  deriving Repr, DecidableEq, ToJson, FromJson

structure IssuerCase where
  farmer : Option EntityIncomeLaw.CooperativeAmounts
  cooperative : Bool
  exemptOutside521 : Bool
  savings : Bool
  insurance : Bool
  ruralUtility : Bool
  payment : Patron.Payment
  treatment : Patron.Treatment
  kind : CoopKind
  occurrence : California.Date
  nonpatronOrFederalAllocatedToPatron : Bool := false
  byAgreementFixedByProductsNotEarnings : Bool := false
  writtenForYear : Option Nat := none
  revoked : Option California.Date := none
  bylawAdopted : Option California.Date := none
  copyAndNotice : Option California.Date := none
  effectiveMembershipAndBylaw : Bool := false
  imprintAndCheckEndorsed : Option California.Date := none
  checkDollars : Nat := 0
  opened : Option California.Date := none
  closed : Option California.Date := none
  laterInclusionByRegulation : Option Nat := none
  tenthYearAndFederalPoolAgreement : Bool := false
  priorTimelyNonqualified : Bool := false
  redeemedByIssuer : Bool := false
  face : Nat := 0
  dispositionProceeds : Nat := 0
  basisOfHolder : Nat := 0
  inheritance : Bool := false
  withDeduction : Nat := 0
  withoutDeduction : Nat := 0
  priorTaxDecreaseIncludingLossChanges : Nat := 0
  electNetting : Bool := false
  qualifying381 : Bool := false
  currentEarnings : Nat := 0
  ownAllocationLoss : Nat := 0
  crossPermissibleAfterAcquisition : Nat := 0
  notice : Option California.Date := none
  offsetAndUnitsAndRights : Bool := false
  competitiveHarm : Bool := false
  revisionDemanded : Bool := false
  state : Option Patron.Notice := none
  deriving Repr, FromJson, ToJson

structure IssuerAccount where
  farm : Bool
  covered : Bool
  attributedYear : Nat
  completedCrop : Bool
  writing : Bool
  bylaws : Bool
  qualifiedCheck : Bool
  allocable : Bool
  qualifiedCertificate : Bool
  onIssue : Nat
  onRedemption : Nat
  taxAndRefund : Option (Nat × Nat × Bool)
  patronIncome : Nat
  propertyBasisReduction : Nat
  deferredFace : Nat
  ordinaryDisposition : Nat
  otherGain : Int
  caDeduction : Option Nat
  netEarnings : Nat
  needsNotice : Bool
  deriving Repr, DecidableEq, ToJson

def checkConsentEnd := California.Statute.plusDays 90 ⟨2026,9,15⟩

def formPayment (x : IssuerCase) : IssuerAccount :=
  let farm := x.farmer.any (fun t => (EntityIncomeLaw.farmer t).exemptSubjectToSubchapterTPartOne)
  let org := Patron.federal ⟨farm,x.cooperative,x.exemptOutside521,x.savings || x.insurance,x.ruralUtility⟩
  let unit := x.kind == .perUnit
  let patron := x.kind == .patronage
  let isNotice := patron || x.kind == .nonpatronFarm
  let pool := x.opened.any (fun d => d.valid && d.stamp ≤ x.occurrence.stamp) &&
     x.closed.all (fun d => d.valid && x.occurrence.stamp ≤ d.stamp)
  let eventYear :=
    if !patron then x.occurrence.year
    else x.laterInclusionByRegulation.getD (if pool then (x.closed.map California.Date.year).getD 0 else x.occurrence.year)
  let written := x.writtenForYear.any (· ≤ eventYear) &&
    !x.revoked.any (fun d => d.year < eventYear && !(pool && x.occurrence.stamp < d.stamp))
  let adoptedAfter := if unit then 19661113 else 19621016
  let member := x.effectiveMembershipAndBylaw && x.bylawAdopted.any (fun a =>
    adoptedAfter < a.stamp && x.copyAndNotice.any (fun d => a.stamp ≤ d.stamp && d.stamp < x.occurrence.stamp))
  let agrees := x.payment.validConsent || member || written
  let check := isNotice && !agrees && x.checkDollars > 0 && Patron.timely x.payment &&
    x.imprintAndCheckEndorsed.any (fun d => d.valid && x.payment.payment.stamp ≤ d.stamp && d.stamp ≤ checkConsentEnd.stamp)
  let p := { x.payment with cash := x.payment.cash + (if check then x.checkDollars else 0),
                            validConsent := agrees || check }
  let allocable := org && x.occurrence.valid && match x.kind with
    | .patronage => Patron.patronage p
    | .perUnit => x.byAgreementFixedByProductsNotEarnings
    | .nonpatronFarm => farm && x.nonpatronOrFederalAllocatedToPatron
    | .capitalDividend => farm
  let qualified := allocable && (if unit then agrees else isNotice && Patron.qualified p)
  let deferred := if allocable && !qualified && (isNotice || unit) then p.writtenNoticeFace else 0
  let issued := if allocable then Patron.total p - deferred else 0
  let yearOK := if unit && pool then x.opened.any (fun d => d.year ≤ 2025) && x.closed.all (fun d => d.year ≥ 2025)
                else eventYear == 2025
  let inPeriod := Patron.timely p && (yearOK || x.kind == .capitalDividend) &&
    (x.kind != .capitalDividend || p.payment.year == 2025)
  let priorValid := org && x.priorTimelyNonqualified &&
    (unit || patron || (farm && x.kind == .nonpatronFarm))
  let currentRedemption := if priorValid && x.redeemedByIssuer && Patron.timely p then x.dispositionProceeds else 0
  let ordinaryCap := if priorValid then min (x.face-x.basisOfHolder) (x.dispositionProceeds-x.basisOfHolder) else 0
  let tax := Patron.settle ⟨currentRedemption > 0,x.withDeduction,x.withoutDeduction,x.priorTaxDecreaseIncludingLossChanges⟩
  let treatment := if patron then x.treatment else .expense
  let (issueIncome,issueReduction) := Patron.patron treatment issued
  let (included,reduced) := Patron.patron treatment (issued + ordinaryCap)
  let extra := if priorValid then (x.dispositionProceeds : Int)-x.basisOfHolder-ordinaryCap else 0
  let netting := org && x.electNetting
  let loss := x.ownAllocationLoss + if x.qualifying381 then x.crossPermissibleAfterAcquisition else 0
  let noticeOK := x.offsetAndUnitsAndRights && x.notice.any (fun d => d.valid && d.stamp ≤ 20260915)
  ⟨farm,org,eventYear,org && pool && x.opened.any (fun d => d.stamp < 19780301) && x.tenthYearAndFederalPoolAgreement,
   written,member,check,allocable,qualified,if inPeriod then issued else 0,currentRedemption,
   if currentRedemption > 0 then some tax else none,issueIncome,max issueReduction reduced,deferred,
   included-issueIncome,extra,(x.state.filter Patron.fits).map (Patron.localReturn false),
   x.currentEarnings-(if netting then loss else 0),netting && (!noticeOK || x.revisionDemanded)⟩

def issuerReturn (x : IssuerCase) := some (formPayment x)

def farmIssuer (cash : Nat) : IssuerCase :=
  let store := Patron.store cash
  { farmer := some (EntityIncomeLaw.producers 15000), cooperative := true, exemptOutside521 := false,
    savings := false, insurance := false, ruralUtility := false, payment := store.paid,
    treatment := store.recipient, kind := .patronage, occurrence := ⟨2025,12,30⟩ }

def redeemedIssuer : IssuerCase :=
  { farmIssuer 2000 with
    priorTimelyNonqualified := true, redeemedByIssuer := true, face := 20000,
    dispositionProceeds := 20000, withDeduction := 0, withoutDeduction := 2000,
    priorTaxDecreaseIncludingLossChanges := 3000 }

theorem no_money_test_for_unit_agreements :
    let c := farmIssuer 1999
    (formPayment c).onIssue = 1999 ∧
    (formPayment { c with kind := .perUnit, byAgreementFixedByProductsNotEarnings := true }).onIssue = 10000 ∧
    (formPayment (farmIssuer 2000)).onIssue = 10000 := by decide +kernel

theorem prior_reduction_creates_refund :
    (formPayment redeemedIssuer).taxAndRefund = some (0,1000,true) := by decide +kernel

def farmerQualificationRows (x : IssuerCase) : TradeRows :=
  let v := formPayment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.farm],
   [ok v.farm],
   [ok (x.farmer.any (fun z => EntityIncomeLaw.producerCapital z && z.fixedAnnualRateOnConsiderationBP.getD 0 ≤ max 800 z.stateLegalInterestRateBP))],
   [ok (x.farmer.any (fun z => z.reserveAbsentRequiredOrReasonablyNecessary))],
   [ok (x.farmer.any (fun z => z.salesForNonmemberProducers ≤ z.salesForMembers && z.purchasesForOutsideProducers+z.purchasesForOtherNonmembers ≤ z.purchasesForMembers && 100*z.purchasesForOtherNonmembers ≤ 15*(z.purchasesForMembers+z.purchasesForOutsideProducers+z.purchasesForOtherNonmembers)))],
   [cashProjection x.farmer (fun z => z.salesForUSOrAgencies+z.purchasesForUSOrAgencies)],
   [ok (x.farmer.any (fun z => z.distributesUnder1388j1))],
   [ok (x.farmer.any (fun z => z.valueAddedAnimalProcessing))]]

def scopeOfIssuerRows (x : IssuerCase) : TradeRows :=
  let v := formPayment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.covered],
   [ok v.farm],
   [ok (v.covered && !v.farm)],
   [ok x.exemptOutside521],
   [ok (x.savings || x.insurance)],
   [ok x.savings],
   [ok x.insurance],
   [ok x.ruralUtility],
   [ok v.farm],
   [traceIf x.ruralUtility "See section 501(c)(12)"]]

def paidDuringWindowRows (x : IssuerCase) : TradeRows :=
  let v := formPayment x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let p := x.kind == .patronage
  let u := x.kind == .perUnit
  let farm := x.kind == .nonpatronFarm
  let notice := p || farm
  let issue (b : Bool) := val (v.allocable && b) v.onIssue
  let retro (b : Bool) := val (v.covered && b) v.onRedemption

  List.flatten
    [[[val v.covered (v.onIssue+v.onRedemption)],
      [val v.covered (v.onIssue+v.onRedemption)],
      [issue p],
      [retro p],
      [issue u],
      [retro u],
      [val v.covered (v.onIssue+v.onRedemption)],
      [ok v.farm],
      [issue (x.kind == .capitalDividend)],
      [issue farm],
      [issue farm],
      [retro farm],
      [dateIf v.covered ⟨2026,9,15⟩, dateIf notice checkConsentEnd],
      [day x.opened],
      [countIf (p && x.opened.isSome) v.attributedYear],
      [issue (u && x.opened.isSome)],
      [num x.laterInclusionByRegulation]],
     List.replicate 7 [ok v.completedCrop],
     [[dateIf (v.completedCrop && x.closed.isSome) (x.closed.getD x.occurrence)]]]

def redeemedCertificatesRows (x : IssuerCase) : TradeRows :=
  let v := formPayment x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let has := v.taxAndRefund.isSome

  [[cashProjection v.taxAndRefund (fun z => z.1)],
   [val has x.withDeduction],
   [valueIf has ((x.withoutDeduction : Int)-x.priorTaxDecreaseIncludingLossChanges)],
   [val has x.withoutDeduction],
   [val has x.priorTaxDecreaseIncludingLossChanges],
   [cashProjection v.taxAndRefund (fun z => z.2.1)],
   [val has x.priorTaxDecreaseIncludingLossChanges],
   [ok (v.taxAndRefund.any (fun z => z.2.2))]]

def taxableToMemberRows (x : IssuerCase) : TradeRows :=
  let v := formPayment x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let p := x.kind == .patronage
  let u := x.kind == .perUnit
  let farm := x.kind == .nonpatronFarm
  let notice := p || farm
  let personalUse := match x.treatment with | .personal => true | _ => false

  [[val v.allocable v.patronIncome],
   [val p v.patronIncome],
   [val farm v.patronIncome],
   [val u v.patronIncome],
   [val p v.propertyBasisReduction],
   [val p v.propertyBasisReduction],
   [ok (p && personalUse)],
   [ok x.priorTimelyNonqualified],
   [ok (notice && x.priorTimelyNonqualified)],
   [ok (p && x.priorTimelyNonqualified)],
   [ok (farm && x.priorTimelyNonqualified)],
   [ok (u && x.priorTimelyNonqualified)],
   [ok x.priorTimelyNonqualified],
   [val (v.deferredFace > 0) 0],
   [val x.inheritance x.basisOfHolder],
   [val x.priorTimelyNonqualified v.ordinaryDisposition, valueIf x.priorTimelyNonqualified v.otherGain]]

def cooperativeAgreementsRows (x : IssuerCase) : TradeRows :=
  let v := formPayment x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let p := x.kind == .patronage
  let u := x.kind == .perUnit
  let farm := x.kind == .nonpatronFarm
  let t := x.payment
  let notice := p || farm
  let consent := t.validConsent || v.writing || v.bylaws || v.qualifiedCheck
  let net := v.covered && x.electNetting

  List.flatten
    [[[ok (p && Patron.patronage t)],
      [ok (p && t.volumeOrValue)],
      [ok (p && t.legalPreexistingObligation)],
      [ok (p && t.earningsFromPatronsWithRatableTreatment)],
      [ok (p && !t.earningsFromPatronsWithRatableTreatment)],
      [val notice t.writtenNoticeFace],
      [ok (notice && v.qualifiedCertificate)],
      [ok (notice && t.redeemableAtFaceAndWrittenRightGiven && t.redeemableThroughDayAfterPayment ≥ 90)],
      [ok (notice && consent)],
      [ok (notice && v.qualifiedCertificate)],
      [ok (notice && consent)],
      [ok (notice && v.writing)]],
     List.replicate 3 [ok (notice && v.bylaws)],
     [[val v.qualifiedCheck x.checkDollars],
      [ok (notice && v.writing)],
      [ok (notice && v.writing)],
      [ok (notice && v.bylaws)],
      [day x.revoked],
      [ok (notice && !x.effectiveMembershipAndBylaw)],
      [val v.qualifiedCheck x.checkDollars],
      [val notice v.deferredFace],
      [val v.allocable t.otherPropertyAtFairValue],
      [val v.allocable t.otherPropertyAtFairValue],
      [val v.qualifiedCertificate t.writtenNoticeFace],
      [ok (u && x.byAgreementFixedByProductsNotEarnings)],
      [val u t.writtenNoticeFace],
      [ok (u && v.qualifiedCertificate)],
      [ok (u && v.qualifiedCertificate)],
      [ok (u && v.writing)]],
     List.replicate 3 [ok (u && v.bylaws)],
     [[ok (u && v.writing)],
      [ok (u && v.writing)],
      [ok (u && v.bylaws)],
      [day x.revoked],
      [ok (u && !x.effectiveMembershipAndBylaw)],
      [val u v.deferredFace],
      [val net v.netEarnings],
      [val net v.netEarnings]],
     List.replicate 3 [val (net && x.qualifying381) x.crossPermissibleAfterAcquisition],
     [[dateIf net ⟨2026,9,15⟩]],
     List.replicate 3 [ok (net && x.offsetAndUnitsAndRights)],
     List.replicate 3 [ok (net && x.competitiveHarm)],
     [[ok (net && x.revisionDemanded)],
      [ok (net && x.revisionDemanded)],
      [checkIf v.needsNotice "Issue complete offset notice"],
      [val v.needsNotice v.netEarnings],
      [val net x.currentEarnings, val net x.ownAllocationLoss],
      [ok (x.farmer.any (fun z => z.valueAddedAnimalProcessing))]]]

def perUnitRetainsCalcRule (k : String) (x : IssuerCase) : Option (Resolution IssuerAccount) := do
  guard (["US:521","US:1381","US:1382","US:1383","US:1385","US:1388"].contains k)
  let r ← issuerReturn x
  return .onlyWhen true r r

theorem perUnitRetainsCalc_exact (k : String) (x : IssuerCase) (r : IssuerAccount) :
    resolve (perUnitRetainsCalcRule k) x = some r ↔ permits (perUnitRetainsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive PerUnitRetainsQuestion where
  | farmerQualification (facts : IssuerCase)
  | scopeOfIssuer (facts : IssuerCase)
  | paidDuringWindow (facts : IssuerCase)
  | redeemedCertificates (facts : IssuerCase)
  | taxableToMember (facts : IssuerCase)
  | cooperativeAgreements (facts : IssuerCase)
  deriving Repr, ToJson, FromJson

def perUnitRetainsPlan : PerUnitRetainsQuestion → Plan TradeEffect
  | .farmerQualification x => ⟨"US:521",farmerQualificationRows x⟩
  | .scopeOfIssuer x => ⟨"US:1381",scopeOfIssuerRows x⟩
  | .paidDuringWindow x => ⟨"US:1382",paidDuringWindowRows x⟩
  | .redeemedCertificates x => ⟨"US:1383",redeemedCertificatesRows x⟩
  | .taxableToMember x => ⟨"US:1385",taxableToMemberRows x⟩
  | .cooperativeAgreements x => ⟨"US:1388",cooperativeAgreementsRows x⟩

abbrev perUnitRetainsRule := readPlan perUnitRetainsPlan
theorem perUnitRetains_cases (k : String) (x : PerUnitRetainsQuestion) (v : Judgments TradeEffect) :
    resolve (perUnitRetainsRule k) x = some v ↔ permits (perUnitRetainsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
