import TaxLaw.MarketEntries
import TaxLaw.AttachedAssets
import TaxLaw.OutboundExchange
import TaxLaw.BeneficialRecords
import TaxLaw.StatementThresholds

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
namespace AbroadCopies
deriving instance Repr,ToJson,FromJson for Reorg.Filing, ReturnsData.ForeignActor, ReturnsData.OverseasFirm
end AbroadCopies
inductive AssetForm where
  | account | securities | derivative | entity
  deriving Repr, DecidableEq, ToJson, FromJson

structure BusinessPositions where
  notice : Preparers.Continuing
  portionBP : Nat := 0
  valueBP : Nat := 0
  indirectControl : Bool := false
  domestic : Bool := false
  tradesHere : Bool := false
  partnership : Bool := false
  rulesInForce : Bool := true
  qualifyingOwner : Bool := true
  otherSellerTen : Bool := false
  cfcRequirement : Bool := false
  tenPercentPartRequirement : Bool := false
  related267 : Bool := false
  related482 : Bool := false
  relatedOwner : Bool := false
  transaction : Bool := false
  foreignRelated : Bool := true
  no5472Exception : Bool := false
  recordsFailure : Bool := false
  applicable59A : Bool := false
  summons : Option Date := none
  failureNotice : Option Date := none
  quashed : Bool := false
  agencyGranted : Bool := false
  responds : Bool := false
  litigationPending : Bool := false
  otherReportingPerson : Bool := false
  taxes901 : Nat := 0
  taxes960 : Nat := 0
  grossIncome : Nat := 0
  monthsOrPartBeyond90 : Nat := 0
  state : Option Preparers.Copies := none
  closed : List Date := []
  deriving Repr,ToJson,FromJson

def abroadControl (x : BusinessPositions) :=
  Preparers.controlBps x.portionBP x.valueBP || x.indirectControl
def inbound25 (x : BusinessPositions) := Preparers.domesticBps x.portionBP x.valueBP
def form6038 (x : BusinessPositions) :=
  x.rulesInForce && !x.domestic && x.qualifyingOwner &&
   (abroadControl x || (!x.partnership && x.cfcRequirement) ||
    (x.partnership && x.tenPercentPartRequirement && max x.portionBP x.valueBP ≥ 1000))
def parties5472 (x : BusinessPositions) := x.related267 || x.related482 || x.relatedOwner
def subject5472 (domestic : Bool) (x : BusinessPositions) :=
  !x.partnership && x.domestic == domestic && (if domestic then inbound25 x else x.tradesHere)
def report5472 (domestic : Bool) (x : BusinessPositions) :=
  subject5472 domestic x && x.no5472Exception && x.transaction && parties5472 x
def ftcBeforePenalty (x : BusinessPositions) :=
  let taxes := x.taxes901+if x.partnership then 0 else x.taxes960
  let continuing := (x.notice.daysPastActualNoticeAdjustedForCause.getD 0 : Nat) > 90
  let increments := if continuing then max 1 ((x.monthsOrPartBeyond90+2)/3) else 0
  min (100*max 10000 x.grossIncome) (min 100 (10+5*increments)*taxes)
def daysNinety (event later : Option Date) (closed : List Date) : Option Date := do
  let d ← event
  guard (d.valid && later.all (·.valid))
  let normal := California.Statute.plusDays 90 d
  Returns.following (Remedy.laterDate normal (later.getD normal)) closed
structure BusinessReporting where
  information : Bool
  monetary : Nat
  reduceTaxCents : Nat
  caPenalty : Option Nat
  agencyDetermination : Bool
  quashBy : Option Date
  contestBy : Option Date
  deriving Repr,DecidableEq,ToJson
def reportOnForeign (x : BusinessPositions) : BusinessReporting :=
  let q := form6038 x
  let n := {x.notice with required := q}
  let fine := Preparers.ordinaryForeign n
  let us := if Preparers.active n then ftcBeforePenalty x-100*fine else 0
  let ca := x.state.map (fun r => Preparers.abroadCopies {r with federalControlOrOtherObligation := q})
  ⟨q,fine,us,ca,false,none,none⟩
def foreignInUS (domestic : Bool) (x : BusinessPositions) : BusinessReporting :=
  let e := subject5472 domestic x
  let q := report5472 domestic x
  let wrong := e && x.recordsFailure
  let n := {x.notice with required := wrong || q}
  let summon := e && x.summons.isSome
  let discretion := e && x.foreignRelated && parties5472 x && x.transaction &&
    (!x.agencyGranted || (summon && !x.quashed && !x.responds && x.failureNotice.isSome))
  ⟨q,Preparers.computed 25000 none n,0,x.state.map Preparers.abroadCopies,discretion,
   if summon then daysNinety x.summons none x.closed else none,
   if summon then daysNinety x.failureNotice none x.closed else none⟩
def nonfilerCFC : BusinessPositions :=
  {notice := ⟨true,true,true,some 91⟩,portionBP := 5100,valueBP := 4900,
   grossIncome := 100000,taxes901 := 250000,monthsOrPartBeyond90 := 1}
def nonfiler5472 (isDomestic : Bool) : BusinessPositions :=
  {nonfilerCFC with
    domestic := isDomestic, tradesHere := true,relatedOwner := true,
    transaction := true,no5472Exception := true,portionBP := 2500,valueBP := 0}
structure OutboundReport where
  transfer : Reorg.Filing
  usSubject : Bool
  deemed : Option Date
  outbound : Option Reorg.Offshore
  deriving Repr, ToJson, FromJson

structure HolderRecords where
  record : Preparers.AttachedAssets
  types : List AssetForm
  presumed : Bool
  excludedNonresident : Bool
  exemptPossession : Bool
  specifiedDomestic : Bool
  deriving Repr, ToJson, FromJson

structure OwnerChanges where
  deal : ReturnsData.ForeignActor
  interest : ReturnsData.OverseasFirm
  becomesUS : Bool
  disposed : Bool
  event : Date
  allowedLater : Option Date
  closed : List Date
  deriving Repr, ToJson, FromJson

def penalty926 (x : OutboundReport) :=
  if x.usSubject then Reorg.enforcement x.transfer else (0,0)
def exportBill (x : OutboundReport) : Option (Nat × Nat × Int × Int) := do
  let f ← x.outbound
  let .foreignCorporationNotExcluded := x.transfer.scope | none
  guard (x.usSubject && f.transfer.market == x.transfer.amount && f.transfer.basis == x.transfer.cost)
  let r ← (Reorg.move {f with
    properlyReported := x.transfer.compliant, reasonableCauseWithoutWillfulNeglect := x.transfer.reasonableCauseWithoutWillfulNeglect,
    intentionalDisregard := x.transfer.intentionalDisregard}).toOption
  return (r.usGain,r.stateGain,r.company.federal.netTax,r.company.california.tax)
def proposedOutbound : OutboundReport :=
  ⟨⟨1250000,1050000,.foreignCorporationNotExcluded,false,false,false⟩,true,none,some (Reorg.exportAsset true false)⟩
def assetsOwed (x : HolderRecords) : Option Preparers.PersonalAbroad := do
  let r := x.record
  let applies := (x.specifiedDomestic || r.holder.specifiedIndividualRequiredToFileIncomeTaxReturn)
    && !x.excludedNonresident && !x.exemptPossession
  let h := {r.holder with
    specifiedIndividualRequiredToFileIncomeTaxReturn := applies
    marriedJoint := r.holder.marriedJoint && !x.specifiedDomestic
    qualifiesAbroad := r.holder.qualifiesAbroad && !x.specifiedDomestic}
  let duty := Preparers.hasAssets h
  let n := {r.failedWithIRS with required := duty}
  let s ← (Preparers.statements {r with holder := h,failedWithIRS := n}).toOption
  if !x.presumed || !applies then return s
  return {s with federalDutyHere := true, federalInformationPenalty := Preparers.ordinaryForeign {n with required := true}}
def partnerChange (x : ReturnsData.OverseasFirm) :=
  x.usAndNoRegulatoryException && ((x.acquisitionOrDisposition && x.highestBeforeOrAfterBP ≥ 1000) ||
    x.substantialProportionalChangeBP ≥ 1000)
def tenPercentInterest : OwnerChanges :=
  ⟨⟨90,false,false,true,true,1000,false⟩,⟨true,true,1000,0⟩,false,false,⟨2025,7,1⟩,none,[]⟩

inductive ForeignCompanyResult where
  | business (charge : BusinessReporting)
  | movement (notice : Bool) (fineCents gain : Nat) (company : Option (Nat × Nat × Int × Int))
  | holder (duty : Option Preparers.PersonalAbroad)
  | change (required : Bool) (byDate : Option Date)
  deriving Repr,DecidableEq,ToJson
def foreignControlReportValue (x : BusinessPositions) : ForeignCompanyResult :=
  .business (reportOnForeign x)

def officerHoldingValue (x : OwnerChanges) : ForeignCompanyResult :=
  let need := ReturnsData.foreignStock x.deal
  .change need (if need then daysNinety (some x.event) x.allowedLater x.closed else none)

def foreignOwnedReportValue (x : BusinessPositions) : ForeignCompanyResult :=
  .business (foreignInUS true x)

def outboundNoticeValue (x : OutboundReport) : ForeignCompanyResult :=
  .movement (x.usSubject && Reorg.covered x.transfer.scope)
    (penalty926 x).1 (penalty926 x).2 (exportBill x)

def foreignUSReportValue (x : BusinessPositions) : ForeignCompanyResult :=
  .business (foreignInUS false x)

def foreignAccountAssetsValue (x : HolderRecords) : ForeignCompanyResult :=
  .holder (assetsOwed x)

def interestDisclosureValue (x : OwnerChanges) : ForeignCompanyResult :=
  let need := partnerChange x.interest
  .change need (if need then daysNinety (some x.event) x.allowedLater x.closed else none)

theorem penalty_reduces_ftc_adjustment :
    (reportOnForeign nonfilerCFC).monetary = 20000 ∧
    (reportOnForeign nonfilerCFC).reduceTaxCents = 1750000 := by decide +kernel
theorem owned_twenty_five :
    (foreignInUS true (nonfiler5472 true)).monetary = 50000 ∧
    (foreignInUS true {(nonfiler5472 true) with portionBP := 2499}).monetary = 0 := by decide +kernel
def foreignControlReportRows (x : BusinessPositions) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let s := reportOnForeign x
  let q := s.information
  let c := !x.partnership
  let active := s.monetary > 0

  List.flatten
    [[[ok q],
      [ok q],
      [ok (q && c)],
      [ok q]],
     List.replicate 3 [ok (q && x.transaction)],
     [[ok x.otherSellerTen],
      [ok (c && x.otherSellerTen)],
      [ok (!c && x.otherSellerTen)],
      [ok (q && c)],
      [ok (q && !c)],
      [ok q],
      [ok q],
      [ok x.rulesInForce],
      [ok (q && x.cfcRequirement)],
      [ok (q && x.tenPercentPartRequirement)],
      [val active s.monetary],
      [val active (s.monetary-10000)],
      [pay active s.reduceTaxCents],
      [val active x.taxes901],
      [val (active && c) x.taxes960],
      [pay active (ftcBeforePenalty x)],
      [val active (max 10000 x.grossIncome)],
      [val active 10000],
      [val active x.grossIncome],
      [pay active s.reduceTaxCents],
      [traceIf active "Exclude overlapping taxes"],
      [num x.notice.daysPastActualNoticeAdjustedForCause],
      [ok x.otherReportingPerson],
      [ok q],
      [ok q]],
     List.replicate 3 [ok (c && abroadControl x)],
     List.replicate 5 [ok (!c && abroadControl x)],
     [[ok (!c && max x.portionBP x.valueBP ≥ 1000)],
      [ok q],
      [traceIf true "§7203"],
      [ok x.qualifyingOwner]]]

def officerHoldingRows (x : OwnerChanges) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := x.deal
  let owns := decide (a.maxStockByVoteOrValueIncludingAttributionBP ≥ 1000)
  let need := ReturnsData.foreignStock a

  List.flatten
    [[[ok need],
      [ok (a.citizenOrResidentBecomesOfficerDirector && a.usPersonMeetsTen)]],
     List.replicate 3 [ok (a.usAcquiresOrBecomesUS && owns)],
     [[ok a.treated953cOrTheirUSOfficerDirector],
      [ok (x.becomesUS && owns)],
      [ok a.treated953cOrTheirUSOfficerDirector]],
     List.replicate 3 [countIf owns a.maxStockByVoteOrValueIncludingAttributionBP],
     [[ok need],
      [countIf owns a.maxStockByVoteOrValueIncludingAttributionBP],
      [day (if need then daysNinety (some x.event) x.allowedLater x.closed else none)],
      [ok (a.prescribedInformationRegulationEffectiveDays ≥ 90)],
      [traceIf true "§6679"]]]

def foreignOwnedReportRows (x : BusinessPositions) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let s := foreignInUS true x
  let q := s.information
  let corp := subject5472 true x
  let fine := val (s.monetary > 0) s.monetary
  let j := s.agencyDetermination

  List.flatten
    [[[ok corp],
      [ok x.domestic],
      [ok (inbound25 x)]],
     List.replicate 7 [ok q],
     List.replicate 4 [ok (corp && x.applicable59A)],
     [[ok corp],
      [ok (inbound25 x)],
      [countIf corp x.portionBP],
      [countIf corp x.valueBP],
      [ok (inbound25 x)],
      [ok (parties5472 x)],
      [ok x.relatedOwner],
      [ok x.related267],
      [ok x.related482],
      [ok x.transaction],
      [ok x.transaction]],
     List.replicate 3 [checkIf corp "Use special §318 attribution"],
     [[fine],
      [fine],
      [ok (corp && x.recordsFailure)],
      [fine],
      [val corp (s.monetary-25000)],
      [num x.notice.daysPastActualNoticeAdjustedForCause],
      [ok (corp && !x.agencyGranted)],
      [day x.summons],
      [day x.summons],
      [ok (!x.quashed)],
      [day x.failureNotice]],
     List.replicate 5 [ok j],
     [[day s.quashBy],
      [day s.contestBy],
      [ok x.litigationPending],
      [ok x.litigationPending],
      [traceIf true "§7203"]]]

def outboundNoticeRows (x : OutboundReport) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let f := x.transfer
  let kind : Nat := match f.scope with | .foreignCorporationNotExcluded => 0 | .foreignPartnership .. => 1 | _ => 2

  [[ok x.usSubject],
   [ok (kind < 2)],
   [ok (kind == 0)],
   [ok (kind == 1)],
   [ok (kind == 2)],
   [ok (x.usSubject && Reorg.covered f.scope)],
   [ok (kind == 1)],
   [ok (match f.scope with | .foreignPartnership _ n => decide (n ≥ 1000) | _ => false)],
   [ok (match f.scope with | .foreignPartnership n _ => decide (n > 100000) | _ => false)],
   [val true f.amount],
   [day x.deemed],
   [pay true (penalty926 x).1, val true (penalty926 x).2],
   [ok f.reasonableCauseWithoutWillfulNeglect],
   [ok f.intentionalDisregard]]

def foreignUSReportRows (x : BusinessPositions) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let s := foreignInUS false x
  let q := s.information
  let corp := subject5472 false x
  let fine := val (s.monetary > 0) s.monetary
  let j := s.agencyDetermination

  List.flatten
    [[[ok corp],
      [ok q],
      [ok corp]],
     List.replicate 3 [ok q],
     [[fine],
      [fine],
      [ok x.recordsFailure],
      [fine],
      [ok (!x.agencyGranted)],
      [day x.summons],
      [day x.summons],
      [ok (!x.quashed)],
      [day x.failureNotice],
      [ok j],
      [ok j],
      [day s.contestBy, day s.quashBy],
      [ok (parties5472 x)]]]

def foreignAccountAssetsRows (x : HolderRecords) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let v1 := assetsOwed x
  let q := v1.any (·.federalDutyHere)
  let fee := (v1.map (·.federalInformationPenalty)).getD 0
  let k (t : AssetForm) := ok (q && x.types.contains t)

  List.flatten
    [[[ok q],
      [ok q],
      [k .account],
      [ok (q && x.types.any (· != .account))],
      [k .securities],
      [k .derivative],
      [k .entity],
      [ok q],
      [k .account],
      [k .securities]],
     List.replicate 3 [ok (q && (x.types.contains .derivative || x.types.contains .entity))],
     [[val q x.record.holder.aggregatePeakUnderReportingRules],
      [val q fee],
      [val q (fee-10000)]],
     List.replicate 4 [ok x.presumed],
     [[ok x.specifiedDomestic],
      [ok (!x.record.failedWithIRS.unexcusedFailure)],
      [checkIf q "Review assets reported on other forms"],
      [checkIf q "Review assets reported on other forms"],
      [ok x.excludedNonresident],
      [ok x.exemptPossession]]]

def interestDisclosureRows (x : OwnerChanges) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let f := x.interest
  let need := partnerChange f

  [[ok f.usAndNoRegulatoryException],
   [ok (f.acquisitionOrDisposition && !x.disposed)],
   [ok (f.acquisitionOrDisposition && x.disposed)],
   [countIf need f.substantialProportionalChangeBP],
   [ok need],
   [ok need],
   [day (if need then daysNinety (some x.event) x.allowedLater x.closed else none)],
   [countIf need f.highestBeforeOrAfterBP],
   [traceIf true "§6679"]]

inductive ForeignDocumentsQuestion where
  | foreignControlReport (facts : BusinessPositions)
  | officerHolding (facts : OwnerChanges)
  | foreignOwnedReport (facts : BusinessPositions)
  | outboundNotice (facts : OutboundReport)
  | foreignUSReport (facts : BusinessPositions)
  | foreignAccountAssets (facts : HolderRecords)
  | interestDisclosure (facts : OwnerChanges)
  deriving Repr, ToJson, FromJson

def foreignDocumentsPlan : ForeignDocumentsQuestion → Plan TradeEffect
  | .foreignControlReport x => ⟨"US:6038",foreignControlReportRows x⟩
  | .officerHolding x => ⟨"US:6046",officerHoldingRows x⟩
  | .foreignOwnedReport x => ⟨"US:6038A",foreignOwnedReportRows x⟩
  | .outboundNotice x => ⟨"US:6038B",outboundNoticeRows x⟩
  | .foreignUSReport x => ⟨"US:6038C",foreignUSReportRows x⟩
  | .foreignAccountAssets x => ⟨"US:6038D",foreignAccountAssetsRows x⟩
  | .interestDisclosure x => ⟨"US:6046A",interestDisclosureRows x⟩

abbrev foreignDocumentsRule := readPlan foreignDocumentsPlan
theorem foreignDocuments_cases (k : String) (x : ForeignDocumentsQuestion) (v : Judgments TradeEffect) :
    resolve (foreignDocumentsRule k) x = some v ↔ permits (foreignDocumentsRule k) x v :=
  prescribed_effect _ _ _

def foreignDocumentsAnswer (x : ForeignDocumentsQuestion) :=
  some (match x with
    | .foreignControlReport q => foreignControlReportValue q
    | .officerHolding q => officerHoldingValue q
    | .foreignOwnedReport q => foreignOwnedReportValue q
    | .outboundNotice q => outboundNoticeValue q
    | .foreignUSReport q => foreignUSReportValue q
    | .foreignAccountAssets q => foreignAccountAssetsValue q
    | .interestDisclosure q => interestDisclosureValue q)

def foreignDocumentsCalcRule (k : String) (x : ForeignDocumentsQuestion) : Option (Resolution ForeignCompanyResult) := do
  let ok : Bool := match x with
    | .foreignControlReport _ => k == "US:6038"
    | .officerHolding _ => k == "US:6046"
    | .foreignOwnedReport _ => k == "US:6038A"
    | .outboundNotice _ => k == "US:6038B"
    | .foreignUSReport _ => k == "US:6038C"
    | .foreignAccountAssets _ => k == "US:6038D"
    | .interestDisclosure _ => k == "US:6046A"
  guard ok
  let r ← foreignDocumentsAnswer x
  return .onlyWhen true r r

theorem foreignDocumentsCalc_exact (k : String) (x : ForeignDocumentsQuestion) (r : ForeignCompanyResult) :
    resolve (foreignDocumentsCalcRule k) x = some r ↔ permits (foreignDocumentsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
