import TaxLaw.MarketEntries
import TaxLaw.OldEstatePreview
import TaxLaw.EstateAdministration
import TaxLaw.DomicileElection
import TaxLaw.LegacyRefund
import TaxLaw.LegacyAssess
import TaxLaw.LegacyLien
import TaxLaw.OldCaseReview
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
namespace LegacyTransferRecords
deriving instance Repr, ToJson, FromJson for Legacy.Place, Legacy.AssetSituation, Legacy.Parties, Legacy.Secret
end LegacyTransferRecords

def formerDeficiency (gst : Bool) (v : Legacy.Inquiry) : Option Nat :=
  if Legacy.timelyAssess gst v then
    some (if Legacy.noLimit v then v.controllerCents else v.controllerCents-v.returnCents)
  else none

structure LegacyTransferFacts where
  periodBegins : California.Date := ⟨2025,1,1⟩
  principalCents : Nat := 0
  treasuryBasisPoints : Nat := 0
  approvedRefundDays : Nat := 0
  leap : Bool := false
  lateDayRateAndLeap : List (Nat × Nat × Bool) := []
  earlyRefundDayRateAndLeap : List (Nat × Nat × Bool) := []
  citedAsParty : Bool := false
  reasonableExpenses : Nat := 0
  hearing14201 : Bool := false
  fixingTax : Bool := false
  deathTaxDispute : Bool := false
  declarationSigned : Bool := false
  fundCents : Nat := 0
  estateRefundsCents : Nat := 0
  skippedRefundsCents : Nat := 0
  controllerOrdered : Bool := false
  item : Option Legacy.AssetSituation := none
  returnFile : Option Legacy.Assessment := none
  audit : Option Legacy.Inquiry := none
  lien : Option Legacy.Enforcement := none
  party : Option Legacy.Parties := none
  district : Option Legacy.Place := none
  secret : Option Legacy.Secret := none
  panel : Option Legacy.Panel := none
  deriving Repr, FromJson, ToJson

structure CaliforniaTransferAccount where
  localAsset : Option Bool
  estate : Option Legacy.BillOld
  skipped : Option Legacy.BillOld
  estateDeficient : Option Nat
  skipDeficient : Option Nat
  deficientInterest : Nat
  rate : Option ((Nat × Nat) × Nat)
  refundInterest : Nat
  secured : Option Legacy.Secured
  confidential : Option Bool
  funding : (Nat × Nat × Nat)
  deriving Repr, DecidableEq, ToJson

def formerPickup (x : LegacyTransferFacts) : CaliforniaTransferAccount :=
  let assessed := x.returnFile.bind fun q => (Legacy.pickupReview q).toOption
  let skipped := x.returnFile.any (fun p => match p.kind with | .skipped _ => true | _ => false)
  let accrue (s : List (Nat × Nat × Bool)) :=
    Reciprocal.interestCents x.principalCents (s.map fun p => ⟨p.1,p.2.1,p.2.2⟩)
  let rate := Legacy.refundRate x.periodBegins x.treasuryBasisPoints
  let interest := match rate with
    | none => accrue x.earlyRefundDayRateAndLeap
    | some p => DRD.ratio (p.2*x.approvedRefundDays) (10000*(if x.leap then 366 else 365)) x.principalCents
  { localAsset := x.item.map (Legacy.intangibleLocal)
    estate := if skipped then none else assessed
    skipped := if skipped then assessed else none
    estateDeficient := x.audit.bind (formerDeficiency false)
    skipDeficient := x.audit.bind (formerDeficiency true)
    deficientInterest := accrue x.lateDayRateAndLeap
    rate := rate
    refundInterest := interest
    secured := x.lien.map (Legacy.burden false)
    confidential := x.secret.map (Legacy.confidential)
    funding := Legacy.allocation x.fundCents x.estateRefundsCents x.skippedRefundsCents x.controllerOrdered }

def applyFormerPickup (x : LegacyTransferFacts) := some (formerPickup x)
def estateAccount (y : Nat) : LegacyTransferFacts :=
  {returnFile := some (Legacy.generationExample y),principalCents := 365000,
   treasuryBasisPoints := 520,approvedRefundDays := 30}

theorem legacy_credit_ended_2005 :
    (formerPickup (estateAccount 2004)).skipped.map (·.liableCents) = some 6000000 ∧
    (formerPickup (estateAccount 2005)).skipped.map (·.liableCents) = some 0 ∧
    (formerPickup (estateAccount 2025)).refundInterest = 1500 := by decide +kernel

def estateHistory13402Rows (x : LegacyTransferFacts) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.item.any (fun z => z.grossFederal && (Legacy.intangibleLocal z || (!z.intangible && z.situatedHereByOtherLaw))))],
   [ok (x.item.any (fun z => z.domiciledHere && Legacy.intangibleLocal z))],
   [ok (x.item.any (fun z => z.nonresidentUS && Legacy.intangibleLocal z))]]

def estateHistory13501Rows (x : LegacyTransferFacts) : TradeRows :=
  let v := formerPickup x
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let estateDue := v.estate.bind Legacy.BillOld.returnDue

  [[day estateDue],
   [centProjection (v.estate.filter fun t => t.returnDue.isSome) (·.liableCents)],
   [traceIf estateDue.isSome "Controller receives true copy of federal return"]]

def estateHistory13516Rows (x : LegacyTransferFacts) : TradeRows :=
  let v := formerPickup x
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let last (skip : Bool) := day ((x.audit.filter fun q => !Legacy.noLimit q).map (Legacy.ordinaryLimit skip))

  [[centProjection v.estateDeficient (fun z => z)],
   [last false]]

def estateHistory13550Rows (x : LegacyTransferFacts) : TradeRows :=
  let v := formerPickup x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay true v.deficientInterest],
   [ok (x.periodBegins.year == 1999 || x.periodBegins.year == 2000)]]

def estateHistory13563Rows (x : LegacyTransferFacts) : TradeRows :=
  let v := formerPickup x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let auction (m : Nat) := num ((v.rate.filter fun p => p.1.2 == m).map fun p => p.1.1*100 + m)

  [[pay v.rate.isNone v.refundInterest],
   [fractionProjection v.rate (fun p => (Int.ofNat p.2,10000))],
   [ratioIf v.rate.isSome 5 100],
   [ratioIf v.rate.isSome x.treasuryBasisPoints 10000],
   [auction 1],
   [auction 7],
   [pay v.rate.isSome v.refundInterest]]

def estateHistory13610Rows (x : LegacyTransferFacts) : TradeRows :=
  let v := formerPickup x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.secured.any (fun z => z != .none))],
   [ok x.lien.isSome],
   [ok (x.lien.any (fun z => !Legacy.notPastTen z.action z.deficiency && !z.noticeTimely7171AndStillLive))],
   [ok (x.lien.any (fun z => !z.commencedWithinFiveYears && z.protectedGoodFaithAcquirer && (Succession.later z.due 60).stamp < z.action.stamp))],
   [ok (v.secured.any (fun z => z == .proceeds))],
   [ok (v.secured.any (fun z => z == .subordinatePlusProceeds))]]

def estateHistory13830Rows (x : LegacyTransferFacts) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.party.isSome],
   [ok (x.party.any (fun z => Legacy.isExecutor z))],
   [ok (x.party.any (fun z => z.controllerOrDesignatedReciprocal))],
   [ok x.deathTaxDispute],
   [ok (x.party.any (fun z => z.didOrMayTakeCountedInterest))],
   [ok (x.district.any (fun z => Legacy.placeIn z))],
   [ok x.panel.isSome]]

def estateHistory14151Rows (x : LegacyTransferFacts) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[ok x.citedAsParty],
   [traceIf x.citedAsParty "May retain local or outside counsel or representative"],
   [val x.citedAsParty x.reasonableExpenses]]

def estateHistory14202Rows (x : LegacyTransferFacts) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let hearing := x.hearing14201

  [[ok hearing],
   [traceIf hearing "Controller may compel attendance"],
   [traceIf hearing "Powers of superior court referee"]]

def estateHistory14203Rows (x : LegacyTransferFacts) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let hearing := x.hearing14201

  [[ok (hearing || x.fixingTax)],
   [traceIf hearing "Subpoena witnesses, books and papers"],
   [ok x.fixingTax]]

def estateHistory14251Rows (x : LegacyTransferFacts) : TradeRows :=
  let v := formerPickup x
  let ok (b : Bool) := traceIf b "Applicable"
  let secrecy := ok (v.confidential.getD false)

  [[secrecy],
   [ok (x.secret.any (fun z => Legacy.unauthorizedDisclosure z))]]

def estateHistory14302Rows (x : LegacyTransferFacts) : TradeRows :=
  let v := formerPickup x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay true x.fundCents],
   [pay true v.funding.1],
   [pay x.controllerOrdered v.funding.2.1]]

def estateHistory16710Rows (x : LegacyTransferFacts) : TradeRows :=
  let v := formerPickup x

  [[centProjection v.skipped (fun z => z.liableCents)],
   [centProjection v.skipped (fun z => z.liableCents)]]

def estateHistory16720Rows (x : LegacyTransferFacts) : TradeRows :=
  let v := formerPickup x
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let skipDue := v.skipped.bind Legacy.BillOld.returnDue

  [[day skipDue],
   [traceIf skipDue.isSome "Attach duplicate federal return"]]

def estateHistory16721Rows (x : LegacyTransferFacts) : TradeRows :=
  let v := formerPickup x
  let ok (b : Bool) := traceIf b "Applicable"
  let skipDue := v.skipped.bind Legacy.BillOld.returnDue

  [[traceIf skipDue.isSome "Supply Controller-prescribed information and form"],
   [ok (skipDue.isSome && x.declarationSigned)]]

def estateHistory16730Rows (x : LegacyTransferFacts) : TradeRows :=
  let v := formerPickup x
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let last (skip : Bool) := day ((x.audit.filter fun q => !Legacy.noLimit q).map (Legacy.ordinaryLimit skip))

  [[centProjection v.skipDeficient (fun z => z)],
   [last true]]

def estateHistory16910Rows (x : LegacyTransferFacts) : TradeRows :=
  let v := formerPickup x
  let ok (b : Bool) := traceIf b "Applicable"
  let secrecy := ok (v.confidential.getD false)

  [[secrecy],
   [ok (x.secret.any (fun z => Legacy.unauthorizedDisclosure z))]]

def formerEstateClaimsCalcRule (k : String) (x : LegacyTransferFacts) : Option (Resolution CaliforniaTransferAccount) := do
  guard (["CA:13402@RTC13402.20003633","CA:13501@RTC13501.1982153515","CA:13516@RTC13516.1982153515","CA:13550@RTC13550.20003636","CA:13563@RTC13563.20036975","CA:13610@RTC13610.19836452","CA:13830@RTC13830.1982153515","CA:14151@RTC14151.1982153515","CA:14202@RTC14202.1982153515","CA:14203@RTC14203.1982153515","CA:14251@RTC14251.201115569","CA:14302@RTC14302.1982153515","CA:16710@RTC16710.198711384","CA:16720@RTC16720.19771079","CA:16721@RTC16721.19771079","CA:16730@RTC16730.19771079","CA:16910@RTC16910.201115570"].contains k)
  let r ← applyFormerPickup x
  return .onlyWhen true r r

theorem formerEstateClaimsCalc_exact (k : String) (x : LegacyTransferFacts) (r : CaliforniaTransferAccount) :
    resolve (formerEstateClaimsCalcRule k) x = some r ↔ permits (formerEstateClaimsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive FormerEstateClaimsQuestion where
  | estateHistory13402 (facts : LegacyTransferFacts)
  | estateHistory13501 (facts : LegacyTransferFacts)
  | estateHistory13516 (facts : LegacyTransferFacts)
  | estateHistory13550 (facts : LegacyTransferFacts)
  | estateHistory13563 (facts : LegacyTransferFacts)
  | estateHistory13610 (facts : LegacyTransferFacts)
  | estateHistory13830 (facts : LegacyTransferFacts)
  | estateHistory14151 (facts : LegacyTransferFacts)
  | estateHistory14202 (facts : LegacyTransferFacts)
  | estateHistory14203 (facts : LegacyTransferFacts)
  | estateHistory14251 (facts : LegacyTransferFacts)
  | estateHistory14302 (facts : LegacyTransferFacts)
  | estateHistory16710 (facts : LegacyTransferFacts)
  | estateHistory16720 (facts : LegacyTransferFacts)
  | estateHistory16721 (facts : LegacyTransferFacts)
  | estateHistory16730 (facts : LegacyTransferFacts)
  | estateHistory16910 (facts : LegacyTransferFacts)
  deriving Repr, ToJson, FromJson

def formerEstateClaimsPlan : FormerEstateClaimsQuestion → Plan TradeEffect
  | .estateHistory13402 x => ⟨"CA:13402@RTC13402.20003633",estateHistory13402Rows x⟩
  | .estateHistory13501 x => ⟨"CA:13501@RTC13501.1982153515",estateHistory13501Rows x⟩
  | .estateHistory13516 x => ⟨"CA:13516@RTC13516.1982153515",estateHistory13516Rows x⟩
  | .estateHistory13550 x => ⟨"CA:13550@RTC13550.20003636",estateHistory13550Rows x⟩
  | .estateHistory13563 x => ⟨"CA:13563@RTC13563.20036975",estateHistory13563Rows x⟩
  | .estateHistory13610 x => ⟨"CA:13610@RTC13610.19836452",estateHistory13610Rows x⟩
  | .estateHistory13830 x => ⟨"CA:13830@RTC13830.1982153515",estateHistory13830Rows x⟩
  | .estateHistory14151 x => ⟨"CA:14151@RTC14151.1982153515",estateHistory14151Rows x⟩
  | .estateHistory14202 x => ⟨"CA:14202@RTC14202.1982153515",estateHistory14202Rows x⟩
  | .estateHistory14203 x => ⟨"CA:14203@RTC14203.1982153515",estateHistory14203Rows x⟩
  | .estateHistory14251 x => ⟨"CA:14251@RTC14251.201115569",estateHistory14251Rows x⟩
  | .estateHistory14302 x => ⟨"CA:14302@RTC14302.1982153515",estateHistory14302Rows x⟩
  | .estateHistory16710 x => ⟨"CA:16710@RTC16710.198711384",estateHistory16710Rows x⟩
  | .estateHistory16720 x => ⟨"CA:16720@RTC16720.19771079",estateHistory16720Rows x⟩
  | .estateHistory16721 x => ⟨"CA:16721@RTC16721.19771079",estateHistory16721Rows x⟩
  | .estateHistory16730 x => ⟨"CA:16730@RTC16730.19771079",estateHistory16730Rows x⟩
  | .estateHistory16910 x => ⟨"CA:16910@RTC16910.201115570",estateHistory16910Rows x⟩

abbrev formerEstateClaimsRule := readPlan formerEstateClaimsPlan
theorem formerEstateClaims_cases (k : String) (x : FormerEstateClaimsQuestion) (v : Judgments TradeEffect) :
    resolve (formerEstateClaimsRule k) x = some v ↔ permits (formerEstateClaimsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
