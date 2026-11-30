import TaxLaw.MarketEntries
import TaxLaw.PropertySecurity
import TaxLaw.EnterpriseEstateTax
import TaxLaw.FiniteTaxReference

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
open California.Statute (plusDays)
open Procedure (months)
inductive LienPosition where
  | purchaser | secured | mechanic | judgment | competing | none
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PriorityGround where
  | ordinary | securities | motor | retail | casual | personalRepair | propertyTax | assessment | utility | residence | attorney | insurer | account | commercialLoan | commercialBuy | construction | proceeds | farming | obligatory | existing
  deriving Repr, DecidableEq, ToJson, FromJson

inductive FilingVenue where
  | propertyState | homeState | districtClerk | dc
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PurchaseMedium where
  | sale | lease | executory | optionToBuy | renewal
  deriving Repr, DecidableEq, ToJson, FromJson

inductive WithdrawalGround where
  | none | premature | installment | collection | mutual
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ReleaseDocument where
  | none | release | discharge | subordinate | noAttachment
  deriving Repr, DecidableEq, ToJson, FromJson

structure LienNotice where
  assessed : Date
  original : Option Date := none
  cycle : Nat := 0
  latest : Option Date := none
  residenceMove : Option Date := none
  filedNewState : Bool := false
  properLocationAndForm : Bool := true
  indexedIfRequired : Bool := true
  venue : FilingVenue := .propertyState
  businessOrForeign : Bool := false
  withdrawal : WithdrawalGround := .none
  withdrawalFiled : Bool := false
  correctionRequested : Bool := false
  deriving Repr,ToJson,FromJson

structure PriorClaim where
  notice : LienNotice
  accrued : Date
  position : LienPosition
  ground : PriorityGround
  medium : PurchaseMedium := .sale
  earlierSameDay : Bool := false
  price : Nat := 0
  units : Nat := 0
  protectedAmount : Nat := 0
  sameLocalPriority : Bool := false
  additionalAmounts : List Nat := []
  circumstancesVerified : Bool := false
  actualOrImputedKnowledge : Bool := false
  seriesOrResale : Bool := false
  possessionBeforeKnowledge : Bool := false
  continuousPossession : Bool := false
  awareOfHindrance : Bool := false
  localPrecedence : Bool := false
  usSetoff : Nat := 0
  automaticAdvance : Bool := false
  levySatisfiedNoNewNotice : Bool := false
  writtenBeforeFiling : Bool := false
  judgedProtected : Bool := false
  collateralAcquired : Option Date := none
  atFiling : Bool := false
  surety : Bool := false
  subrogated : Bool := false
  forfeiture : Bool := false
  deriving Repr,ToJson,FromJson

def endRefile (n : LienNotice) :=
  let start := if n.assessed.year < 1962 then (⟨1967,12,31⟩ : Date) else plusDays 30 (months n.assessed 120)
  months start (120*n.cycle)
def startRefile (n : LienNotice) :=
  let d := endRefile n
  plusDays 1 (months ⟨d.year-1,d.month,d.day⟩ 0)
def additionalStateFiling (n : LienNotice) (t : Date) :=
  n.residenceMove.any (fun d => (plusDays 90 d).stamp ≤ t.stamp)
def preservedPriority (n : LienNotice) (t : Date) :=
  t.stamp ≥ (startRefile n).stamp && t.stamp ≤ (endRefile n).stamp &&
    (!additionalStateFiling n t || n.filedNewState)
def recognizedFiling (x : PriorClaim) : Option Date := do
  let n := x.notice
  guard (n.properLocationAndForm && n.indexedIfRequired && !n.withdrawalFiled)
  let orig ← n.original
  if x.accrued.stamp ≤ (endRefile n).stamp then return orig
  let t ← n.latest
  if preservedPriority n t then return orig
  guard (t.stamp > (endRefile n).stamp)
  return t
def holderBeforeNotice (x : PriorClaim) :=
  ![LienPosition.competing,.none].contains x.position &&
    !(recognizedFiling x).any (fun d => d.stamp < x.accrued.stamp ||
      (d.stamp == x.accrued.stamp && !x.earlierSameDay))
def localRealCharges (x : PriorClaim) :=
  x.localPrecedence && [PriorityGround.propertyTax,.assessment,.utility].contains x.ground
def advancesProtected (x : PriorClaim) :=
  !x.actualOrImputedKnowledge && (recognizedFiling x).any (fun d => x.accrued.stamp < (plusDays 46 d).stamp)
def protectedCommercialCollateral (x : PriorClaim) :=
  x.collateralAcquired.any (fun t => (recognizedFiling x).any (fun d => t.stamp < (plusDays 46 d).stamp))
def constructionPriority (x : PriorClaim) :=
  [PriorityGround.construction,.proceeds,.farming].contains x.ground
def agreementPriority (x : PriorClaim) : Bool :=
  x.judgedProtected && x.writtenBeforeFiling && match x.ground with
  | .commercialLoan | .commercialBuy => advancesProtected x && protectedCommercialCollateral x
  | .construction | .proceeds | .farming | .obligatory => true
  | .existing => x.atFiling && advancesProtected x
  | _ => false
/-- 2025 casual sales are strictly below $1,960. Residential repairs include $9,790. -/
def priorityDespiteNotice (x : PriorClaim) : Bool :=
  let unaware := !x.actualOrImputedKnowledge
  let buys := x.position == .purchaser
  match x.ground with
  | .securities => (buys || x.position == .secured) && unaware
  | .motor => buys && unaware && x.possessionBeforeKnowledge
  | .retail => buys && !x.awareOfHindrance
  | .casual => buys && unaware && !x.seriesOrResale && x.price < 1960
  | .personalRepair => x.continuousPossession
  | .propertyTax | .assessment | .utility => localRealCharges x
  | .residence => x.position == .mechanic && x.units > 0 && x.units ≤ 4 && x.price ≤ 9790
  | .attorney => x.protectedAmount > x.usSetoff
  | .insurer => unaware || x.automaticAdvance || x.levySatisfiedNoNewNotice
  | .account => unaware
  | _ => false
def claimBeforeIRS (x : PriorClaim) :=
  x.circumstancesVerified && (holderBeforeNotice x || priorityDespiteNotice x || agreementPriority x)
def incidentalsPriority (x : PriorClaim) :=
  if x.sameLocalPriority && x.position != .purchaser then (x.additionalAmounts.take 6).sum else 0
def protectedLienClaim (x : PriorClaim) :=
  if claimBeforeIRS x then
    (if x.ground == .attorney then x.protectedAmount-x.usSetoff else x.protectedAmount) + incidentalsPriority x
    else 0
def casualPurchase : PriorClaim :=
  {notice := {assessed := ⟨2020,1,2⟩,original := some ⟨2025,1,2⟩,venue := .homeState},
   accrued := ⟨2025,1,4⟩,position := .purchaser,ground := .casual,circumstancesVerified := true,price := 1959}

structure InheritancePledge where
  transfer : Date
  considered : Date
  prior : Option PriorClaim := none
  gift : Bool := false
  taxUnpaid : Nat := 0
  due : Bool := false
  expired : Bool := false
  approvedExpenses : Bool := false
  recipientLiable : Bool := false
  value : Nat := 0
  transferredToBuyer : Bool := false
  fiduciaryDischarged : Option Date := none
  specialNotice : Option Date := none
  agreementSigned : Bool := false
  authorityDesignated : Bool := false
  survivesPeriod : Bool := false
  propertyPledged : Bool := false
  installment : Option EstateInstallments := none
  deficiencyPortion : Bool := false
  paidDeferred : Nat := 0
  unpaidInterestAdditionsCosts : Nat := 0
  requiredFirstFourInterest : Nat := 0
  paidInterest : Nat := 0
  encumbrances : Nat := 0
  currentNetPropertyAndBond : Nat := 0
  additionDemand : Option Date := none
  curedWithinNinety : Bool := false
  priorAfterAcceleration : Bool := false
  specialUseElection : Option Date := none
  adjustedTaxDifference : Nat := 0
  recapturePaid : Bool := false
  noMoreRecapture : Bool := false
  securitySubstitution : Bool := false
  deriving Repr,ToJson,FromJson
def installmentSecured (x : InheritancePledge) :=
  let principal := if x.deficiencyPortion then estateDeficiencySelected else initialEstateSelected
  (x.installment.map principal).getD 0
def securityMaximum (x : InheritancePledge) :=
  installmentSecured x+x.requiredFirstFourInterest
def start6166Lien (x : InheritancePledge) : Option Date := do
  guard (installmentSecured x > 0 && !x.gift && x.agreementSigned && x.authorityDesignated &&
     x.survivesPeriod && x.propertyPledged)
  match x.fiduciaryDischarged, x.specialNotice with
  | some a, some b => if a.stamp ≤ b.stamp then some a else some b
  | none,b => b
  | a,none => a
def installmentLienLive (x : InheritancePledge) :=
  (start6166Lien x).any (fun d => d.stamp ≤ x.considered.stamp) &&
    !x.expired && x.paidDeferred < installmentSecured x
def shortCollateral (x : InheritancePledge) :=
  if installmentLienLive x then
    (installmentSecured x-x.paidDeferred) + (x.requiredFirstFourInterest-x.paidInterest) -
      x.currentNetPropertyAndBond
  else 0
def accelerationOnCollateral (x : InheritancePledge) :=
  shortCollateral x > 0 && !x.curedWithinNinety &&
    x.additionDemand.any (fun d => x.considered.stamp > (plusDays 90 d).stamp)
def specialLienHolder (x : InheritancePledge) :=
  x.prior.any fun p =>
    p.circumstancesVerified && (localRealCharges p ||
      ((constructionPriority p || p.position == .mechanic) && !x.priorAfterAcceleration) ||
      (![LienPosition.none,.competing].contains p.position &&
        !x.specialNotice.any (fun d => d.stamp ≤ p.accrued.stamp)))
def specialUseLive (x : InheritancePledge) :=
  x.specialUseElection.any (fun d => d.stamp ≤ x.considered.stamp) &&
    !x.gift && !x.recapturePaid && !x.noMoreRecapture && !x.expired && !x.securitySubstitution
def regularTransferLien (x : InheritancePledge) :=
  x.transfer.stamp ≤ x.considered.stamp && x.considered.stamp < (months x.transfer 120).stamp &&
    x.taxUnpaid > 0 && !x.expired && !(x.approvedExpenses && !x.gift) &&
    !installmentLienLive x && !specialUseLive x
def statutoryTransferPriority (x : InheritancePledge) :=
  x.prior.any (fun p => p.circumstancesVerified && (p.position == .mechanic || priorityDespiteNotice p))
def personalTransferLiability (x : InheritancePledge) :=
  if x.due && x.recipientLiable && !x.expired then min x.value x.taxUnpaid else 0
def familyPledge : InheritancePledge :=
  {transfer := inheritedFirm.death,considered := ⟨2025,12,28⟩, taxUnpaid := 2000000,value := 1900000,
   installment := some inheritedFirm,agreementSigned := true,authorityDesignated := true,
   survivesPeriod := true,propertyPledged := true,specialNotice := some ⟨2025,11,10⟩,
   requiredFirstFourInterest := 189000,currentNetPropertyAndBond := 2190000}

structure LienCertificate where
  thirdParty : DueProcess.ThirdParty
  kind : ReleaseDocument := .none
  releaseFinding : Option Date := none
  fullBond : Bool := false
  unsatisfied : Nat := 0
  remainingProperty : Nat := 0
  higherClaims : Nat := 0
  paid : Nat := 0
  federalInterest : Nat := 0
  saleProceedsFund : Bool := false
  giftEstateProvided : Bool := false
  subordinatePriority : Nat := 0
  increasesCollection : Bool := false
  specialUseStillSecured : Bool := false
  confusion : Bool := false
  priorNotice : Bool := false
  filed : Bool := false
  reacquired : Bool := false
  revocationQualified : Bool := false
  revocationMail : Option Date := none
  revocationFile : Option Date := none
  errorAppeal : Bool := false
  erroneousOn : Option Date := none
  lesserAgencyValue : Option Nat := none
  deriving Repr,ToJson,FromJson
def sufficientRemaining (x : LienCertificate) : Bool :=
  x.remainingProperty ≥ 2*(x.unsatisfied+x.higherClaims)
def possibleDischarge (x : LienCertificate) :=
  sufficientRemaining x || x.paid ≥ x.federalInterest || x.saleProceedsFund || x.giftEstateProvided
def lienSubordination (x : LienCertificate) :=
  (x.subordinatePriority > 0 && x.paid ≥ x.subordinatePriority) || x.increasesCollection || x.specialUseStillSecured
def reinstateLien (x : LienCertificate) : Option Date := do
  guard ((x.kind == .release || x.kind == .noAttachment) && x.revocationQualified)
  let mailed ← x.revocationMail
  if x.priorNotice then x.revocationFile.map (Remedy.laterDate mailed) else some mailed
def substituteReduction (x : LienCertificate) :=
  let p := x.thirdParty.request
  if DueProcess.mustDischarge p then
    DueProcess.agencyReduction p.furnished x.unsatisfied (x.lesserAgencyValue.getD p.agencyValue) else 0
def substituteRequest : LienCertificate :=
  {thirdParty := DueProcess.attending .deposit false 61,kind := .discharge,unsatisfied := 22500,
   federalInterest := 26000,filed := true}

inductive LienResult where
  | priority (recognized : Option Date) (start finish : Date) (prevails : Bool) (amount : Nat) (canWithdraw : Bool)
  | transfer (propertyInEstate otherProperty : Bool) (deadline : Date) (personal : Nat)
  | installments (face : Nat) (start : Option Date) (attached protectedHolder : Bool)
      (maximum initialBond additional : Nat) (cure : Option Date) (accelerate : Bool)
  | recapture (attached protectedHolder : Bool) (amount : Nat)
  | documents (release : Option Date) (optionalDischarge subordinate noAttachment : Bool)
      (thirdParty : Option DueProcess.Remedies) (reduction : Nat) (reinstate : Option Date) (reattach : Bool)
  | error (expedited : Option Date)
  | ref (source : String)
  deriving Repr,DecidableEq,ToJson

def securityPriorityValue (x : PriorClaim) : LienResult :=
  .priority (recognizedFiling x) (startRefile x.notice) (endRefile x.notice)
    (claimBeforeIRS x) (protectedLienClaim x) (x.notice.withdrawal != .none)

def tenYearPledgeValue (x : InheritancePledge) : LienResult :=
  let a := regularTransferLien x
  .transfer (a && !x.transferredToBuyer && !statutoryTransferPriority x)
    (a && x.transferredToBuyer) (months x.transfer 120) (personalTransferLiability x)

def dischargeOptionsValue (x : LienCertificate) : LienResult :=
  .documents (DueProcess.ordinaryRelease x.releaseFinding) (possibleDischarge x) (lienSubordination x)
    x.confusion (DueProcess.remedies x.thirdParty).toOption (substituteReduction x) (reinstateLien x)
    (x.kind == .discharge && x.reacquired)

def wrongfulLienErrorValue (x : LienCertificate) : LienResult :=
  .error (x.erroneousOn.map (plusDays 14))

def otherLienStatutesValue (x : Fin 6) : LienResult :=
  .ref (["5004","523 of such title 11","545 and 724 of such title 11","1328 of such title 11","2410 of Title 28 of the United States Code","3713(a) of title 31 , United States Code"][x.val]?.getD "")

def enterpriseSecurityValue (x : InheritancePledge) : LienResult :=
  let live := installmentLienLive x
  let amount := installmentSecured x
  let ceiling := if amount > 0 then securityMaximum x else 0
  .installments (if live then amount-x.paidDeferred+x.unpaidInterestAdditionsCosts else 0)
    (start6166Lien x) live (live && specialLienHolder x)
    ceiling (ceiling-(x.value-x.encumbrances)) (shortCollateral x)
    (x.additionDemand.map (plusDays 90)) (accelerationOnCollateral x)

def specialUsePledgeValue (x : InheritancePledge) : LienResult :=
  .recapture (specialUseLive x) (specialUseLive x && specialLienHolder x)
    (if specialUseLive x then x.adjustedTaxDifference else 0)

theorem indexed_priority_bounds :
    claimBeforeIRS casualPurchase ∧ !claimBeforeIRS {casualPurchase with price := 1960} ∧
    claimBeforeIRS {casualPurchase with ground := .residence,position := .mechanic,units := 4,price := 9790} :=
    by decide +kernel
theorem pledge_displaces_ordinary_lien :
    installmentLienLive familyPledge ∧ !regularTransferLien familyPledge ∧
    securityMaximum familyPledge = 2189000 ∧ shortCollateral familyPledge = 0 := by decide +kernel
theorem discharge_with_priority_liens :
    sufficientRemaining {substituteRequest with higherClaims := 500, remainingProperty := 46000} ∧
    !sufficientRemaining {substituteRequest with higherClaims := 500, remainingProperty := 45999} := by decide +kernel
def securityPriorityRows (x : PriorClaim) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let n := x.notice
  let a := recognizedFiling x
  let v := claimBeforeIRS x
  let y := x.ground
  let c := v && (y == .commercialLoan || y == .commercialBuy)
  let b := x.position == .purchaser
  let g (w : PriorityGround) := val (v && y == w) (protectedLienClaim x)

  List.flatten
    [[[ok (x.circumstancesVerified && holderBeforeNotice x)],
      [ok (x.circumstancesVerified && priorityDespiteNotice x)],
      [g .securities],
      [ok (v && y == .securities && x.position == .purchaser)],
      [ok (v && y == .securities && x.position == .secured)]],
     List.replicate 3 [g .motor],
     [[g .retail],
      [g .casual],
      [g .personalRepair],
      [ok (v && localRealCharges x)],
      [g .propertyTax],
      [g .assessment],
      [g .utility],
      [g .residence],
      [g .attorney],
      [g .insurer],
      [ok (v && y == .insurer && !x.actualOrImputedKnowledge)],
      [ok (v && y == .insurer && x.automaticAdvance)],
      [ok (v && y == .insurer && x.levySatisfiedNoNewNotice)],
      [g .account],
      [ok (v && agreementPriority x)],
      [ok (v && agreementPriority x)],
      [ok c],
      [ok (v && constructionPriority x)],
      [g .obligatory],
      [ok (v && agreementPriority x)],
      [ok c],
      [ok c],
      [g .commercialLoan],
      [g .commercialBuy],
      [dateIf c x.accrued],
      [day (if c then x.collateralAcquired else none)],
      [ok c],
      [g .commercialBuy],
      [ok (v && constructionPriority x)],
      [ok (v && constructionPriority x)],
      [g .construction],
      [g .proceeds],
      [g .farming],
      [g .farming],
      [ok (v && constructionPriority x)],
      [g .construction],
      [g .proceeds],
      [g .farming]],
     List.replicate 3 [g .obligatory],
     List.replicate 3 [ok (v && x.surety && y == .obligatory)],
     List.replicate 3 [g .existing],
     [[val v (incidentalsPriority x)],
      [val (v && x.sameLocalPriority && x.position != .purchaser) (x.additionalAmounts[0]?.getD 0)],
      [val (v && x.sameLocalPriority && x.position != .purchaser) (x.additionalAmounts[1]?.getD 0)],
      [val (v && x.sameLocalPriority && x.position != .purchaser) (x.additionalAmounts[2]?.getD 0)],
      [val (v && x.sameLocalPriority && x.position != .purchaser) (x.additionalAmounts[3]?.getD 0)],
      [val (v && x.sameLocalPriority && x.position != .purchaser) (x.additionalAmounts[4]?.getD 0)],
      [val (v && x.sameLocalPriority && x.position != .purchaser) (x.additionalAmounts[5]?.getD 0)],
      [val v (incidentalsPriority x)],
      [day a],
      [ok (a.isSome && n.venue == .propertyState)],
      [ok (a.isSome && n.venue == .homeState)],
      [ok (a.isSome && n.venue == .districtClerk)],
      [ok (a.isSome && n.venue == .dc)],
      [day a],
      [ok (a.isSome && n.venue == .propertyState)],
      [ok (a.isSome && n.venue == .homeState)],
      [ok n.businessOrForeign],
      [day a]],
     List.replicate 4 [ok (n.venue == .propertyState && n.indexedIfRequired)],
     List.replicate 3 [day a],
     List.replicate 4 [ok (n.latest.any (preservedPriority n))],
     [[ok (n.latest.any (additionalStateFiling n))],
      [dateIf true (startRefile n), dateIf true (endRefile n)],
      [dateIf (n.cycle == 0) (endRefile n)],
      [dateIf (n.cycle > 0) (endRefile n)],
      [dateIf (n.assessed.year < 1962) ⟨1967,12,31⟩],
      [ok x.circumstancesVerified],
      [ok (x.position == .secured)],
      [ok (x.position == .mechanic)],
      [ok (y == .motor)],
      [ok (y == .securities)],
      [day a],
      [ok b],
      [ok (b && x.medium == .lease)],
      [ok (b && x.medium == .executory)],
      [ok (b && x.medium == .optionToBuy)],
      [ok (b && x.medium == .renewal)],
      [ok b],
      [ok x.actualOrImputedKnowledge],
      [ok x.subrogated],
      [ok x.forfeiture]],
     List.replicate 4 [val (y == .casual) 1960, val (y == .residence) 9790],
     [[ok (n.withdrawal != .none)],
      [ok (n.withdrawal == .premature)],
      [ok (n.withdrawal == .installment)],
      [ok (n.withdrawal == .collection)],
      [ok (n.withdrawal == .mutual)],
      [ok n.withdrawalFiled],
      [ok (n.withdrawalFiled && n.correctionRequested)]]]

def tenYearPledgeRows (x : InheritancePledge) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let a := regularTransferLien x

  [[ok (a && !x.gift)],
   [val (a && !x.gift && !x.transferredToBuyer) x.taxUnpaid],
   [val (!x.gift && x.recipientLiable) (personalTransferLiability x)],
   [ok (a && x.fiduciaryDischarged.isSome && x.transferredToBuyer)],
   [val (a && x.gift) x.taxUnpaid, val x.gift (personalTransferLiability x)],
   [ok (statutoryTransferPriority x)],
   [val (statutoryTransferPriority x) ((x.prior.map incidentalsPriority).getD 0)]]

def dischargeOptionsRows (x : LienCertificate) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let o := x.thirdParty.request
  let d := DueProcess.mustDischarge o
  let us := (DueProcess.remedies x.thirdParty).toOption.bind (·.us)
  let c := (!x.priorNotice || x.filed) && (reinstateLien x).isNone && !x.reacquired

  List.flatten
    [[[day (DueProcess.ordinaryRelease x.releaseFinding)],
      [ok (x.releaseFinding.isSome && !x.fullBond)],
      [ok (x.releaseFinding.isSome && x.fullBond)],
      [ok (sufficientRemaining x)],
      [ok (x.paid ≥ x.federalInterest)],
      [val (x.paid ≥ x.federalInterest) x.paid],
      [ok (x.federalInterest == 0)],
      [val true x.higherClaims],
      [ok x.saleProceedsFund],
      [ok d],
      [val (d && o.substitute == .deposit) o.furnished],
      [val (d && o.substitute == .acceptedBond) o.furnished]],
     List.replicate 3 [val d (substituteReduction x)],
     [[day (us.bind (·.nominalActionDeadlineIfNone))],
      [val (us.bind (·.applyOrCollect)).isSome ((us.bind (·.applyOrCollect)).getD 0)],
      [val (us.bind (·.refundWithInterest)).isSome ((us.bind (·.refundWithInterest)).getD 0)],
      [ok o.debtorIsOwner],
      [ok x.giftEstateProvided],
      [ok (lienSubordination x)],
      [val (x.subordinatePriority > 0 && x.paid ≥ x.subordinatePriority) x.paid],
      [ok x.increasesCollection],
      [ok x.specialUseStillSecured],
      [ok x.confusion],
      [ok c],
      [ok (c && x.kind == .release)],
      [ok (c && x.kind == .discharge)],
      [ok (c && x.kind == .subordinate)],
      [ok (c && x.kind == .noAttachment)],
      [ok x.revocationQualified],
      [day x.revocationMail],
      [day x.revocationFile],
      [day (reinstateLien x)],
      [ok (x.kind == .discharge && x.reacquired)],
      [checkIf x.priorNotice "Proper filing office"],
      [checkIf x.fullBond "7101"]]]

def wrongfulLienErrorRows (x : LienCertificate) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[ok x.errorAppeal],
   [day (x.erroneousOn.map (plusDays 14)), traceIf x.erroneousOn.isSome "Expedite and state filing error"]]

def otherLienStatutesRows (x : Fin 6) : TradeRows :=


  [[checkIf (x.val == 0) "5004"],
   [checkIf (x.val == 1) "523 of such title 11"],
   [checkIf (x.val == 2) "545 and 724 of such title 11"],
   [checkIf (x.val == 3) "1328 of such title 11"],
   [checkIf (x.val == 4) "2410 of Title 28 of the United States Code"],
   [checkIf (x.val == 5) "3713(a) of title 31 , United States Code"]]

def enterpriseSecurityRows (x : InheritancePledge) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := installmentLienLive x
  let d := installmentSecured x
  let p := a && specialLienHolder x

  [[val a (d-x.paidDeferred+x.unpaidInterestAdditionsCosts)],
   [ok x.propertyPledged],
   [ok x.survivesPeriod],
   [ok x.propertyPledged],
   [val (d > 0) (securityMaximum x)],
   [val (d > 0) d],
   [val (d > 0) x.requiredFirstFourInterest],
   [val (d > 0) (x.value-x.encumbrances)],
   [val (d > 0) (securityMaximum x-(x.value-x.encumbrances))],
   [ok x.agreementSigned],
   [ok x.agreementSigned],
   [ok x.authorityDesignated],
   [day x.specialNotice],
   [day (start6166Lien x)],
   [ok p],
   [ok (p && x.prior.any localRealCharges)],
   [ok (p && x.prior.any (fun q => q.position == .mechanic))],
   [ok (p && x.prior.any constructionPriority)],
   [ok x.priorAfterAcceleration],
   [traceIf a "6324 displaced"],
   [val a (shortCollateral x), day (x.additionDemand.map (plusDays 90)), ok (accelerationOnCollateral x)],
   [traceIf (d > 0 && x.agreementSigned && x.authorityDesignated) "No separate bond demand"],
   [ok a],
   [val (d > 0) d],
   [val (d > 0) x.requiredFirstFourInterest],
   [ok a],
   [val x.deficiencyPortion d]]

def specialUsePledgeRows (x : InheritancePledge) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[val (specialUseLive x) x.adjustedTaxDifference],
   [day x.specialUseElection],
   [ok (x.expired || x.recapturePaid)],
   [ok x.noMoreRecapture],
   [ok (specialUseLive x && specialLienHolder x)],
   [ok x.specialUseElection.isSome],
   [ok x.securitySubstitution]]

inductive LienPrioritiesQuestion where
  | securityPriority (facts : PriorClaim)
  | tenYearPledge (facts : InheritancePledge)
  | dischargeOptions (facts : LienCertificate)
  | wrongfulLienError (facts : LienCertificate)
  | otherLienStatutes (facts : Fin 6)
  | enterpriseSecurity (facts : InheritancePledge)
  | specialUsePledge (facts : InheritancePledge)
  deriving Repr, ToJson, FromJson

def lienPrioritiesPlan : LienPrioritiesQuestion → Plan TradeEffect
  | .securityPriority x => ⟨"US:6323",securityPriorityRows x⟩
  | .tenYearPledge x => ⟨"US:6324",tenYearPledgeRows x⟩
  | .dischargeOptions x => ⟨"US:6325",dischargeOptionsRows x⟩
  | .wrongfulLienError x => ⟨"US:6326",wrongfulLienErrorRows x⟩
  | .otherLienStatutes x => ⟨"US:6327",otherLienStatutesRows x⟩
  | .enterpriseSecurity x => ⟨"US:6324A",enterpriseSecurityRows x⟩
  | .specialUsePledge x => ⟨"US:6324B",specialUsePledgeRows x⟩

abbrev lienPrioritiesRule := readPlan lienPrioritiesPlan
theorem lienPriorities_cases (k : String) (x : LienPrioritiesQuestion) (v : Judgments TradeEffect) :
    resolve (lienPrioritiesRule k) x = some v ↔ permits (lienPrioritiesRule k) x v :=
  prescribed_effect _ _ _

def lienPrioritiesAnswer (x : LienPrioritiesQuestion) :=
  some (match x with
    | .securityPriority q => securityPriorityValue q
    | .tenYearPledge q => tenYearPledgeValue q
    | .dischargeOptions q => dischargeOptionsValue q
    | .wrongfulLienError q => wrongfulLienErrorValue q
    | .otherLienStatutes q => otherLienStatutesValue q
    | .enterpriseSecurity q => enterpriseSecurityValue q
    | .specialUsePledge q => specialUsePledgeValue q)

def lienPrioritiesCalcRule (k : String) (x : LienPrioritiesQuestion) : Option (Resolution LienResult) := do
  let ok : Bool := match x with
    | .securityPriority _ => k == "US:6323"
    | .tenYearPledge _ => k == "US:6324"
    | .dischargeOptions _ => k == "US:6325"
    | .wrongfulLienError _ => k == "US:6326"
    | .otherLienStatutes _ => k == "US:6327"
    | .enterpriseSecurity _ => k == "US:6324A"
    | .specialUsePledge _ => k == "US:6324B"
  guard ok
  let r ← lienPrioritiesAnswer x
  return .onlyWhen true r r

theorem lienPrioritiesCalc_exact (k : String) (x : LienPrioritiesQuestion) (r : LienResult) :
    resolve (lienPrioritiesCalcRule k) x = some r ↔ permits (lienPrioritiesCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
