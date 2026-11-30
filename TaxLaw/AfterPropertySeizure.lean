import TaxLaw.MarketEntries
import TaxLaw.Foreclosed
import TaxLaw.FiniteTaxReference

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
open California.Statute (plusDays)
open Procedure (months)
inductive SurrenderHolder where
  | possessor | policy | bank | fiduciary
  deriving Repr, DecidableEq, ToJson, FromJson

inductive SeizedAsset where
  | personal | shares | debt | vehicle | land
  deriving Repr, DecidableEq, ToJson, FromJson

inductive LevyReturnType where
  | original | currency | sale | treasurySale
  deriving Repr, DecidableEq, ToJson, FromJson
structure CustodyDemand where
  holder : SurrenderHolder
  served : Date
  balance : Nat
  judicialPart : Nat
  laterAdvance : Nat
  ordinaryAdvance : Nat
  taxYield : Nat
  actuallySurrendered : Nat
  interestOnDefault : Nat
  costs : Nat
  validDemand : Bool
  liabilityPaid : Bool
  reasonableCause : Bool
  deriving Repr, ToJson, FromJson

structure WastingSale where
  valuation : Nat
  payment : Nat
  perishable : Bool
  readilyFound : Bool
  acceptableBond : Bool
  withinTerms : Bool
  deriving Repr, ToJson, FromJson

structure InterestPeriod6343 where
  days : Nat
  annualBps : Nat
  leap : Bool
  deriving Repr, ToJson, FromJson

def surrenderAmount (x : CustodyDemand) :=
  let policy := if x.holder == .policy then x.laterAdvance-x.ordinaryAdvance else 0
  if x.validDemand then min x.taxYield (x.balance+policy-x.judicialPart) else 0
def surrenderWhen (x : CustodyDemand) :=
  if !x.validDemand then none else some (plusDays (match x.holder with
    | .policy => 90 | .bank => 22 | _ => 0) x.served)
def defaultingCustodian (x : CustodyDemand) :=
  let missing := surrenderAmount x-x.actuallySurrendered
  if missing == 0 then (0,0,0) else
    DueProcess.refusing ⟨true,missing,x.taxYield,x.interestOnDefault,x.costs,x.reasonableCause⟩
def perishableOwner (x : WastingSale) :=
  x.perishable && x.readilyFound && x.withinTerms && (x.payment ≥ x.valuation || x.acceptableBond)
structure AdvertisedLevy where
  asset : SeizedAsset
  publicNotice : Date
  scheduled : Date
  sale : Date
  minimum : Nat
  cash : DueProcess.Proceeds
  daysLater : Nat
  highest : Option Nat := none
  ownerRequested : Option (Date × Nat) := none
  adverseTimely : Bool := false
  timelyProperNotices : Bool := true
  correctLocation : Bool := true
  barred : Bool := false
  presalePaid : Bool := false
  indivisible : Bool := false
  sealedBids : Bool := false
  bestInterest : Bool := false
  deferredUntil : Option Date := none
  paidAmount : Nat := 0
  defaulted : Bool := false
  readvertisedAndSold : Bool := false
  qualifiedRedemption : Bool := false
  tenderedCents : Nat := 0
  paidPriorRedemption : Bool := false
  laterPayments : List (Nat × Nat) := []
  certificateSurrendered : Bool := false
  certificateIssued : Bool := false
  validDeed : Bool := false
  claimJunior : Bool := false
  certifiedRecord : Bool := false
  deriving Repr,ToJson,FromJson
def preliminarySale (x : AdvertisedLevy) :=
  DueProcess.saleTerms ⟨x.timelyProperNotices,civilDay x.scheduled-civilDay x.publicNotice,x.correctLocation,
    x.minimum,x.highest,x.ownerRequested.map (·.2),x.adverseTimely⟩
def expeditedSaleBy (x : AdvertisedLevy) : Option Date := do
  let days ← (preliminarySale x).2.2
  let request ← x.ownerRequested
  some (plusDays days request.1)
def saleDatesMet (x : AdvertisedLevy) :=
  (preliminarySale x).1 && x.sale.valid2025 && x.scheduled.stamp ≤ x.sale.stamp &&
    x.sale.stamp ≤ (months x.scheduled 1).stamp && !x.barred && !x.presalePaid &&
    !x.deferredUntil.any (fun t => t.stamp < x.sale.stamp || t.stamp > (months x.sale 1).stamp)
def toUnitedStates (x : AdvertisedLevy) :=
  saleDatesMet x && (preliminarySale x).2.1.isNone && x.bestInterest
def saleBid (x : AdvertisedLevy) :=
  if !saleDatesMet x then none else if toUnitedStates x then some x.minimum
  else (preliminarySale x).2.1
def saleComplete (x : AdvertisedLevy) :=
  (saleBid x).any (fun n => toUnitedStates x || (!x.defaulted && x.paidAmount == n))
def receiptsOfSale (x : AdvertisedLevy) :=
  {x.cash with collectedExcludingRefusalPenalty := (saleBid x).getD 0}
def estateSoldByLevy (x : AdvertisedLevy) : DueProcess.PropertySale :=
  ⟨receiptsOfSale x,x.sale,x.daysLater,x.asset == .land,x.qualifiedRedemption,false,
    x.certificateSurrendered,x.claimJunior,saleComplete x && !x.paidPriorRedemption⟩
/-- Later payments are dollars and elapsed days after the sale. 2025 and 2026
    both have 365 days. Compute each tranche from the date it was paid. -/
def redemptionTotal (x : AdvertisedLevy) : Option Nat := do
  let q := estateSoldByLevy x
  guard (saleComplete x && !x.paidPriorRedemption && DueProcess.within q)
  let total := (saleBid x).getD 0
  let later := (x.laterPayments.map (·.1)).sum
  guard (later ≤ total && x.laterPayments.all (fun p => p.2 ≤ x.daysLater))
  let tranches := (total-later,0) :: x.laterPayments
  some ((tranches.map fun p =>
    DueProcess.priceCents {q with cash := {q.cash with collectedExcludingRefusalPenalty := p.1},
                                  daysLater := x.daysLater-p.2}).sum)
def redemptionPaid (x : AdvertisedLevy) :=
  x.presalePaid || x.paidPriorRedemption || (redemptionTotal x).any (fun n => x.tenderedCents ≥ n)
def levyDeedDue (x : AdvertisedLevy) :=
  (DueProcess.mustDeed (estateSoldByLevy x) || (toUnitedStates x && x.asset == .land && x.daysLater > 180)) &&
    saleComplete x && !x.paidPriorRedemption
def passesTitle (x : AdvertisedLevy) :=
  DueProcess.conveyance (x.asset == .land) (levyDeedDue x && x.validDeed)
    (saleComplete x && x.certificateIssued) x.claimJunior
def sampleForeclosure : AdvertisedLevy :=
  {asset := .land,publicNotice := ⟨2025,6,2⟩,scheduled := ⟨2025,7,3⟩,sale := ⟨2025,7,3⟩,
   minimum := 58000,cash := ⟨60000,1500,0,37800,true⟩,daysLater := 1,highest := some 60000,
   paidAmount := 60000,qualifiedRedemption := true,certificateIssued := true}

structure LevyReversal where
  kind : LevyReturnType
  levy : Date
  receivedOrSold : Date
  returned : Date
  wrongful : Bool := false
  premature : Bool := false
  paidOrExpired : Bool := false
  releaseHelps : Bool := false
  returnHelps : Bool := false
  installment : Bool := false
  agreementContrary : Bool := false
  priorityJeopardy : Bool := false
  hardship : Bool := false
  excess : Bool := false
  essentialAsset : Bool := false
  uncollectibleWages : Bool := false
  consentMutual : Bool := false
  amountCents : Nat := 0
  treasuryResale : Nat := 0
  interestTo : Option Date := none
  rates : List InterestPeriod6343 := []
  eligiblePlan : Bool := false
  individualPlan : Bool := false
  validDestination : Bool := false
  taxableRothConversion : Bool := false
  returnDueUnextended : Option Date := none
  recontribution : Option Date := none
  recontributedCents : Nat := 0
  deriving Repr,ToJson,FromJson
def releaseLevyNow (x : LevyReversal) :=
  DueProcess.mustRelease ⟨x.paidOrExpired,x.releaseHelps,x.installment,x.agreementContrary || x.priorityJeopardy,
    x.hardship,x.excess,x.essentialAsset,x.uncollectibleWages⟩
def reliefGround (x : LevyReversal) :=
  x.wrongful || x.premature || (x.installment && !x.agreementContrary) || x.returnHelps || x.consentMutual
def mayReturnProperty (x : LevyReversal) :=
  reliefGround x && x.levy.valid && x.returned.valid && x.levy.stamp ≤ x.returned.stamp &&
    (x.kind == .original || x.returned.stamp ≤ (months x.levy 24).stamp)
def reversibleMoney (x : LevyReversal) :=
  if !mayReturnProperty x || x.kind == .original then 0 else
    if x.kind == .treasurySale then max x.amountCents x.treasuryResale else x.amountCents
def returnInterestDue (x : LevyReversal) :=
  reversibleMoney x > 0 && (x.wrongful || (x.premature && x.individualPlan))
def interestOnReturn (x : LevyReversal) : Option Nat := do
  if !returnInterestDue x then return 0
  let stop ← x.interestTo
  guard (x.receivedOrSold.valid && stop.valid && x.levy.stamp ≤ x.receivedOrSold.stamp &&
    x.receivedOrSold.stamp ≤ stop.stamp && stop.stamp ≤ x.returned.stamp &&
    x.returned.stamp ≤ (plusDays 30 stop).stamp &&
    (x.rates.map (·.days)).sum == civilDay stop-civilDay x.receivedOrSold)
  some (Reciprocal.interestCents (reversibleMoney x) (x.rates.map fun p => ⟨p.days,p.annualBps,p.leap⟩))
def retirementReversal (x : LevyReversal) :=
  mayReturnProperty x && (x.wrongful || x.premature) && (x.eligiblePlan || x.individualPlan)
def allowedRollover (x : LevyReversal) : Option Nat := do
  if !retirementReversal x || !x.validDestination then return 0
  let deadline ← x.returnDueUnextended
  let date ← x.recontribution
  if date.stamp < x.returned.stamp || date.stamp > deadline.stamp then return 0
  let interest ← interestOnReturn x
  let principal := if x.kind == .original then x.amountCents else reversibleMoney x
  some (min x.recontributedCents (principal+interest))
def returnedProceeds : LevyReversal :=
  {kind := .treasurySale, levy := ⟨2025,2,5⟩,receivedOrSold := ⟨2025,4,15⟩,
   returned := ⟨2025,4,27⟩, wrongful := true,amountCents := 120000,treasuryResale := 180000,
   interestTo := some ⟨2025,4,20⟩,rates := [⟨5,700,false⟩]}

inductive SeizedProceeds where
  | surrender (day : Option Date) (amount recoverable penaltyCents creditable : Nat) (discharged : Bool)
  | perishable (restore sell : Bool)
  | sale (bid : Option Nat) (expedited : Option Date) (us unsoldReturn reoffer : Bool)
      (forfeiture : Nat) (distribution : Option DueProcess.PaidFromSale)
      (redemptionCents : Option Nat) (redeemed certificate deed title juniorRemoved : Bool)
  | allocation (result : DueProcess.PaidFromSale)
  | returned (mustRelease expedite permissible : Bool) (money : Nat)
      (interest : Option Nat) (notifyPlan : Bool) (rollover relief : Option Nat)
  | ref (source : String)
  deriving Repr,DecidableEq,ToJson
def proceedsAfterLevy (x : AdvertisedLevy) : SeizedProceeds :=
  let defaulted := saleDatesMet x && x.defaulted
  let a := saleComplete x
  .sale (saleBid x) (expeditedSaleBy x) (toUnitedStates x)
    (saleDatesMet x && (saleBid x).isNone) (defaulted && x.deferredUntil.isNone)
    (if defaulted && x.readvertisedAndSold then x.paidAmount else 0)
    (if a then some (DueProcess.distribute (receiptsOfSale x)) else none)
    (redemptionTotal x) (redemptionPaid x) a (levyDeedDue x) (passesTitle x).1 (passesTitle x).2

def refusalAmountsValue (x : CustodyDemand) : SeizedProceeds :=
  let a := defaultingCustodian x
  .surrender (surrenderWhen x) (surrenderAmount x) a.1 (50*a.2.1) a.2.2
    (x.validDemand && (x.actuallySurrendered ≥ surrenderAmount x || x.liabilityPaid))

def auctionTimingValue (x : AdvertisedLevy) : SeizedProceeds :=
  proceedsAfterLevy x

def perishableAuctionValue (x : WastingSale) : SeizedProceeds :=
  .perishable (perishableOwner x) (x.perishable && !perishableOwner x)

def redemptionDeadlineValue (x : AdvertisedLevy) : SeizedProceeds :=
  proceedsAfterLevy x

def deedAfterLevyValue (x : AdvertisedLevy) : SeizedProceeds :=
  proceedsAfterLevy x

def seizedTitleValue (x : AdvertisedLevy) : SeizedProceeds :=
  proceedsAfterLevy x

def foreclosureRecordValue (x : AdvertisedLevy) : SeizedProceeds :=
  proceedsAfterLevy x

def collectionDistributionValue (x : DueProcess.Proceeds) : SeizedProceeds :=
  .allocation (DueProcess.distribute x)

def wrongfulReversalValue (x : LevyReversal) : SeizedProceeds :=
  let rollover := allowedRollover x
  .returned (releaseLevyNow x) x.essentialAsset (mayReturnProperty x) (reversibleMoney x)
    (interestOnReturn x) (retirementReversal x) rollover (if x.taxableRothConversion then some 0 else rollover)

def levyCitationsValue (x : Fin 7) : SeizedProceeds :=
  .ref (["6502 and 6503","6502(a) and 6503(a)(1)","6502(a)","7804(c)","6807 and 7506","6807","7506"][x.val]?.getD "")

theorem no_deed_during_redemption :
    !levyDeedDue {sampleForeclosure with daysLater := 180,certificateSurrendered := true} ∧
    levyDeedDue {sampleForeclosure with daysLater := 181,certificateSurrendered := true} := by decide +kernel
theorem federal_resale_controls_return :
    reversibleMoney returnedProceeds = 180000 ∧
    reversibleMoney {returnedProceeds with treasuryResale := 100000} = 120000 := by decide +kernel
theorem sales_proceeds_conserved (p : DueProcess.Proceeds) :
    let r := DueProcess.distribute p
    r.expenses + r.propertyTax + r.levyCredit + r.surplus = p.collectedExcludingRefusalPenalty := by
  unfold DueProcess.distribute
  dsimp
  omega
def refusalAmountsRows (x : CustodyDemand) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := defaultingCustodian x

  [[val x.validDemand (surrenderAmount x)],
   [day (if x.holder == .policy then surrenderWhen x else none)],
   [val (x.holder == .policy) (surrenderAmount x)],
   [val (x.holder == .policy) (surrenderAmount x)],
   [day (if x.holder == .bank then surrenderWhen x else none)],
   [val true a.1, val true a.2.2],
   [pay (!x.reasonableCause) (50*a.2.1)],
   [ok (x.validDemand && (x.actuallySurrendered ≥ surrenderAmount x || x.liabilityPaid))],
   [ok (x.holder == .fiduciary)]]

def auctionTimingRows (x : AdvertisedLevy) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let q := saleDatesMet x
  let b := saleBid x

  [[ok x.timelyProperNotices],
   [ok x.timelyProperNotices],
   [ok x.indivisible],
   [dateIf q x.sale],
   [val q x.minimum],
   [val q x.minimum],
   [ok x.bestInterest],
   [val (b.isSome && !toUnitedStates x) (b.getD 0)],
   [val (toUnitedStates x) x.minimum],
   [val (q && b.isNone) x.cash.allowedExpenses],
   [ok q],
   [ok q],
   [ok (q && !x.sealedBids)],
   [ok (q && x.sealedBids)],
   [ok q],
   [ok q],
   [day x.deferredUntil],
   [ok q],
   [dateIf q (months x.scheduled 1)],
   [val (q && x.defaulted && x.readvertisedAndSold) x.paidAmount],
   [checkIf (!q) "7433"],
   [day (expeditedSaleBy x)],
   [ok x.barred]]

def perishableAuctionRows (x : WastingSale) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val x.perishable x.valuation],
   [ok (perishableOwner x)],
   [val (perishableOwner x && x.payment ≥ x.valuation) x.payment],
   [ok (perishableOwner x && x.acceptableBond)],
   [ok (x.perishable && !perishableOwner x)]]

def redemptionDeadlineRows (x : AdvertisedLevy) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let a := saleComplete x

  [[ok x.presalePaid],
   [dateIf (a && x.asset == .land) (plusDays 180 x.sale)],
   [pay (redemptionTotal x).isSome ((redemptionTotal x).getD 0)],
   [ok (a && redemptionPaid x)]]

def deedAfterLevyRows (x : AdvertisedLevy) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let a := saleComplete x

  [[ok a],
   [ok (levyDeedDue x)],
   [ok (levyDeedDue x && toUnitedStates x)]]

def seizedTitleRows (x : AdvertisedLevy) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let a := saleComplete x
  let t := (passesTitle x).1
  let c := DueProcess.distribute (receiptsOfSale x)
  let k := t && x.asset != .land

  List.flatten
    [List.replicate 3 [ok k],
     [[ok (k && x.asset == .shares)],
      [ok (k && x.asset == .debt)],
      [ok (k && x.asset == .vehicle)]],
     List.replicate 3 [ok (t && x.asset == .land)],
     [[ok (passesTitle x).2],
      [val a c.surplus],
      [val a c.surplus]]]

def foreclosureRecordRows (x : AdvertisedLevy) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let a := saleComplete x
  let c := DueProcess.distribute (receiptsOfSale x)

  [[ok a],
   [ok (a && x.certifiedRecord)],
   [traceIf a "Send record excluding purchaser names"],
   [traceIf a "Send record excluding purchaser names"],
   [val a c.levyCredit],
   [val a c.balanceStillDue]]

def collectionDistributionRows (x : DueProcess.Proceeds) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let d := DueProcess.distribute x

  [[val true x.collectedExcludingRefusalPenalty],
   [val true d.expenses],
   [val true d.propertyTax],
   [val true d.levyCredit],
   [val true d.surplus, ok d.creditOrRefundEstablished.isSome]]

def wrongfulReversalRows (x : LevyReversal) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := retirementReversal x
  let u := returnInterestDue x
  let i := interestOnReturn x
  let m := reversibleMoney x
  let q := mayReturnProperty x
  let r := (allowedRollover x).getD 0

  List.flatten
    [[[ok (releaseLevyNow x)],
      [ok x.paidOrExpired],
      [ok x.releaseHelps],
      [ok (x.installment && !x.agreementContrary && !x.priorityJeopardy)],
      [ok x.hardship],
      [ok x.excess],
      [ok (x.installment && x.priorityJeopardy)],
      [traceIf x.essentialAsset "Expedite"],
      [ok (releaseLevyNow x)],
      [ok (q && x.wrongful)],
      [ok (q && x.kind == .original)],
      [pay (q && x.kind == .currency) m],
      [pay (q && (x.kind == .sale || x.kind == .treasurySale)) m],
      [dateIf (x.kind != .original) (months x.levy 24)],
      [pay (u && i.isSome) (i.getD 0)],
      [dateIf (u && x.kind == .currency) x.receivedOrSold],
      [dateIf (u && x.kind != .currency) x.receivedOrSold]],
     List.replicate 3 [ok (q && !x.wrongful)],
     [[ok x.premature],
      [ok (x.installment && !x.agreementContrary)],
      [ok x.returnHelps],
      [ok x.consentMutual],
      [traceIf (q && !u && !x.wrongful) "No interest"],
      [ok x.uncollectibleWages],
      [ok a],
      [pay a r],
      [pay a m],
      [pay (a && i.isSome) (i.getD 0)],
      [day (if a then x.returnDueUnextended else none)],
      [dateIf a x.returned]],
     List.replicate 3 [pay a r],
     [[pay (a && !x.taxableRothConversion) r],
      [ok (a && x.taxableRothConversion)],
      [ok (a && x.premature && x.individualPlan)],
      [ok (a && x.validDestination)]]]

def levyCitationsRows (x : Fin 7) : TradeRows :=


  [[checkIf (x.val == 0) "For period within which levy may be begun in case of—"],
   [checkIf (x.val == 1) "6502(a) and 6503(a)(1)"],
   [checkIf (x.val == 2) "6502(a)"],
   [checkIf (x.val == 3) "7804(c)"],
   [checkIf (x.val == 4) "For provisions relating to—"],
   [checkIf (x.val == 5) "6807"],
   [checkIf (x.val == 6) "7506"]]

inductive SeizureAndReleaseQuestion where
  | refusalAmounts (facts : CustodyDemand)
  | auctionTiming (facts : AdvertisedLevy)
  | perishableAuction (facts : WastingSale)
  | redemptionDeadline (facts : AdvertisedLevy)
  | deedAfterLevy (facts : AdvertisedLevy)
  | seizedTitle (facts : AdvertisedLevy)
  | foreclosureRecord (facts : AdvertisedLevy)
  | collectionDistribution (facts : DueProcess.Proceeds)
  | wrongfulReversal (facts : LevyReversal)
  | levyCitations (facts : Fin 7)
  deriving Repr, ToJson, FromJson

def seizureAndReleasePlan : SeizureAndReleaseQuestion → Plan TradeEffect
  | .refusalAmounts x => ⟨"US:6332",refusalAmountsRows x⟩
  | .auctionTiming x => ⟨"US:6335",auctionTimingRows x⟩
  | .perishableAuction x => ⟨"US:6336",perishableAuctionRows x⟩
  | .redemptionDeadline x => ⟨"US:6337",redemptionDeadlineRows x⟩
  | .deedAfterLevy x => ⟨"US:6338",deedAfterLevyRows x⟩
  | .seizedTitle x => ⟨"US:6339",seizedTitleRows x⟩
  | .foreclosureRecord x => ⟨"US:6340",foreclosureRecordRows x⟩
  | .collectionDistribution x => ⟨"US:6342",collectionDistributionRows x⟩
  | .wrongfulReversal x => ⟨"US:6343",wrongfulReversalRows x⟩
  | .levyCitations x => ⟨"US:6344",levyCitationsRows x⟩

abbrev seizureAndReleaseRule := readPlan seizureAndReleasePlan
theorem seizureAndRelease_cases (k : String) (x : SeizureAndReleaseQuestion) (v : Judgments TradeEffect) :
    resolve (seizureAndReleaseRule k) x = some v ↔ permits (seizureAndReleaseRule k) x v :=
  prescribed_effect _ _ _

def seizureAndReleaseAnswer (x : SeizureAndReleaseQuestion) :=
  some (match x with
    | .refusalAmounts q => refusalAmountsValue q
    | .auctionTiming q => auctionTimingValue q
    | .perishableAuction q => perishableAuctionValue q
    | .redemptionDeadline q => redemptionDeadlineValue q
    | .deedAfterLevy q => deedAfterLevyValue q
    | .seizedTitle q => seizedTitleValue q
    | .foreclosureRecord q => foreclosureRecordValue q
    | .collectionDistribution q => collectionDistributionValue q
    | .wrongfulReversal q => wrongfulReversalValue q
    | .levyCitations q => levyCitationsValue q)

def seizureAndReleaseCalcRule (k : String) (x : SeizureAndReleaseQuestion) : Option (Resolution SeizedProceeds) := do
  let ok : Bool := match x with
    | .refusalAmounts _ => k == "US:6332"
    | .auctionTiming _ => k == "US:6335"
    | .perishableAuction _ => k == "US:6336"
    | .redemptionDeadline _ => k == "US:6337"
    | .deedAfterLevy _ => k == "US:6338"
    | .seizedTitle _ => k == "US:6339"
    | .foreclosureRecord _ => k == "US:6340"
    | .collectionDistribution _ => k == "US:6342"
    | .wrongfulReversal _ => k == "US:6343"
    | .levyCitations _ => k == "US:6344"
  guard ok
  let r ← seizureAndReleaseAnswer x
  return .onlyWhen true r r

theorem seizureAndReleaseCalc_exact (k : String) (x : SeizureAndReleaseQuestion) (r : SeizedProceeds) :
    resolve (seizureAndReleaseCalcRule k) x = some r ↔ permits (seizureAndReleaseCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
