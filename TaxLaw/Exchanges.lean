import TaxLaw.SourceReading
import TaxLaw.Households

namespace TaxLaw.Disposition
open SourceReading Lean

/-! §1031. One replacement. Independent calculations for deferred
    exchange deadlines, money/other property, later related-party
    sales, and FTB reporting. Zero boot exemption does not waive
    reporting. Ordinary periods only, no disaster postponement. -/
structure Timetable where
  relinquished : Date
  verifiedIdentification : Option Date
  received : Date
  dueWithExtension : Date
  deriving Repr, FromJson, ToJson

def named (t : Timetable) :=
  let limit := civilDay t.relinquished + 45
  civilDay t.received ≤ limit ||
    t.verifiedIdentification.any (fun d => civilDay d ≤ limit)

def receivedOnTime (t : Timetable) : Bool :=
  civilDay t.received ≤ min (civilDay t.relinquished+180) (civilDay t.dueWithExtension)

theorem two_limits (t : Timetable) : receivedOnTime t = true ↔
    civilDay t.received ≤ civilDay t.relinquished+180 ∧ civilDay t.received ≤ civilDay t.dueWithExtension := by
  unfold receivedOnTime; simp; omega

theorem early_receipt (t : Timetable) (early : civilDay t.received ≤ civilDay t.relinquished+45) :
    named {t with verifiedIdentification := none} = true := by simp [named,early]

inductive Use where | productive | investment | primarilyForSale | personal
  deriving DecidableEq

def proper (u : Use) := u == .productive || u == .investment

structure Findings where
  bothReal : Bool
  sameKind : Bool
  crossesUSBorder : Bool
  oldUse : Use
  newUse : Use
  structureAvoids1031f : Bool
  calendar : Timetable

def qualifies (f : Findings) :=
  f.bothReal && f.sameKind && !f.crossesUSBorder && proper f.oldUse && proper f.newUse &&
    !f.structureAvoids1031f && named f.calendar && receivedOnTime f.calendar

-- Adjusted net boot, including relevant net liabilities, expenses
-- and other property. Form 8824 lines 15,16,18. No recapture.
structure Economics where
  replacementValue : Nat
  netBoot : Nat
  allocatedBasisPlusCash : Nat
  deriving Repr, FromJson, ToJson

structure Book where
  realized : Int
  recognized : Int
  deferred : Int
  replacementBasis : Nat
  deriving DecidableEq, Repr, ToJson

def compute (x : Economics) (eligible : Bool) : Book :=
  let profit := (x.replacementValue : Int) + x.netBoot - x.allocatedBasisPlusCash
  let recognized := if eligible then min (max 0 profit) x.netBoot else profit
  let diff := profit-recognized
  ⟨profit,recognized,diff,((x.replacementValue:Int)-diff).toNat⟩

theorem adjusted_identity (x : Economics) (eligible : Bool) :
    let z := compute x eligible
    z.recognized + z.deferred = z.realized ∧
    z.replacementBasis + z.deferred = (x.replacementValue:Int) := by
  unfold compute; split <;> dsimp <;> omega

theorem boot_or_loss (x : Economics) :
    let z := compute x true
    0 ≤ z.recognized ∧ z.recognized ≤ x.netBoot ∧
    (z.realized < 0 → z.recognized = 0 ∧ z.replacementBasis > x.replacementValue) := by
  simp only [compute,↓reduceIte]; omega

structure LaterTransfer where
  related267bOr707b1 : Bool
  earlyConsideringAnySuspendedPeriod : Bool
  eitherPartyDisposedOfCoveredProperty : Bool
  afterFirstDeath : Bool
  section1033WithoutThreatAtOriginalExchange : Bool
  secretaryAcceptsNoPrincipalAvoidanceOnEither : Bool
  stillDeferred : Int
  disposedOn : Date

def early (x : LaterTransfer) := x.related267bOr707b1 && x.earlyConsideringAnySuspendedPeriod &&
  x.eitherPartyDisposedOfCoveredProperty
def protectedTransfer (x : LaterTransfer) := x.afterFirstDeath ||
  x.section1033WithoutThreatAtOriginalExchange || x.secretaryAcceptsNoPrincipalAvoidanceOnEither
def accelerate (x : LaterTransfer) :=
  if early x && !protectedTransfer x then some (x.disposedOn,x.stillDeferred) else none

theorem related_disposition (x : LaterTransfer) :
    Rules.Clauses (early x) (protectedTransfer x) none (some (x.disposedOn,x.stillDeferred)) none
      (accelerate x) := by unfold Rules.Clauses accelerate; grind

inductive Question where
  | exchange (f : Findings) (x : Economics) (noncashBootFMV : Nat)
  | other1035to1037 (e : Economics) (otherwiseQualifies : Bool) (otherFMV : Nat)
  | liability357d (part amount : Nat)
  | partnership761aExclusion (validElection : Bool)
  | later (x : LaterTransfer)
  | clock (lastTransfer : Date) (diminishedRiskByPutCallShortOrOtherDays : Nat)

inductive Treatment where
  | basisAndGain (eligible : Bool) (book : Book) (fmvBasisOfOther : Nat)
  | money (amount : Nat)
  | applyToEachAsset (yes : Bool)
  | laterRecognition (entry : Option (Date × Int))
  | extendedSecondAnniversaryOrdinal (day : Nat)

def likeKind : Question → Treatment
  | .exchange f e other => .basisAndGain (qualifies f) (compute e (qualifies f)) other
  | .other1035to1037 e yes other => .basisAndGain yes (compute e yes) other
  | .liability357d s n => .money (if [1031,1035,1036].contains s then n else 0)
  | .partnership761aExclusion yes => .applyToEachAsset yes
  | .later c => .laterRecognition (accelerate c)
  | .clock d n => .extendedSecondAnniversaryOrdinal (civilDay (ISO.afterMonths d 24) + n)

def nonrecognition : Article "US:1031" := ⟨direct (fun _ => true) likeKind⟩

structure Transition where
  taxableStart : Nat
  oldTransfer : Nat
  newReceipt : Nat
  jointHeadOrSurvivor : Bool
  agiInStartingYear : Int

def actualAfter (x : Transition) := x.oldTransfer > 20190110 && x.newReceipt > 20190110
def realOnly (corporate : Bool) (x : Transition) :=
  actualAfter x && (corporate || x.taxableStart ≥ 20250101 ||
    x.agiInStartingYear ≥ (if x.jointHeadOrSurvivor then 500000 else 250000))

theorem sunset (x : Transition) (now : x.taxableStart ≥ 20250101) :
    realOnly false x = actualAfter x ∧ realOnly true x = actualAfter x := by
  simp [realOnly,now]

def personalLimit : Article "CA:18031.5" := ⟨direct (fun _ => true) (realOnly false)⟩
def corporateLimit : Article "CA:24941.5" := ⟨direct (fun _ => true) (realOnly true)⟩

inductive Form where | none | exchange | annual | finalStatement
  deriving DecidableEq, Repr, ToJson

structure Tracking where
  exchangeTaxableYearStart : Nat
  initialFromCAtoOutsideWithDeferredUnder1031 : Bool
  year : Nat
  completelyRecognizedYear : Option Nat
  failedInformationFiling : Bool
  failedAlsoRequiredReturn : Bool

def filing (p : Tracking) : Form :=
  let origin := p.exchangeTaxableYearStart/10000
  if origin < 2014 || !p.initialFromCAtoOutsideWithDeferredUnder1031 || p.year < origin then .none
  else if p.year == origin then .exchange
  else if p.completelyRecognizedYear == some p.year then .finalStatement
  else if p.completelyRecognizedYear.any (· < p.year) then .none else .annual

-- The FTB instructions require a final statement. The special
-- statutory assessment power is attached only to missed (a) returns.
def reportRequired (p : Tracking) := filing p == .exchange || filing p == .annual
def mayEstimate (p : Tracking) := reportRequired p && p.failedInformationFiling && p.failedAlsoRequiredReturn
def track (p : Tracking) := (filing p,mayEstimate p,"§19087 proposal; issuing standards exempt from Gov. Code ch. 3.5")

theorem two_failures (x : Tracking) :
    mayEstimate x = true ↔ reportRequired x ∧ x.failedInformationFiling ∧ x.failedAlsoRequiredReturn := by
  simp [mayEstimate,and_assoc]

def personalReport : Article "CA:18032" := ⟨direct (fun _ => true) track⟩
def corporateReport : Article "CA:24953" := ⟨direct (fun _ => true) track⟩

-- Runnable land exchange. Unlevered long-held U.S. investment land,
-- one replacement and nonnegative cash received. Same bases, year and
-- gain characterization. No related dealings, exchange costs, prior
-- deferred layers, constructive receipt, recapture or installment sale.
structure Land where
  before : Personal.Input
  acquired : Date
  time : Timetable
  bonaFideInvestmentExchangeAndOrdinaryRules : Bool
  verifyUnrelatedLikeUSLandCashAndSameBasis : Bool
  leavesCA : Bool
  amounts : Economics
  deriving Repr, ToJson, FromJson

structure Outcome where
  identified : Bool
  timely : Bool
  eligible : Bool
  book : Book
  report3840 : Form
  caSourceToTrack : Int
  owner : Personal.Output
  deriving Repr, ToJson

def land (x : Land) : Except String Outcome := do
  let t := x.time
  let b := x.before.base
  if !x.bonaFideInvestmentExchangeAndOrdinaryRules || !x.verifyUnrelatedLikeUSLandCashAndSameBasis ||
      b.california.residence.source?.isSome || x.before.child.isSome ||
      b.household.longTermGains != 0 || b.california.adjustments.otherAdditions != 0 ||
      x.before.rollover?.isSome then
    throw "Use one unrelated CA investment land exchange with equal regular and AMT bases. Resolve other adjustments first."
  if !x.acquired.valid || !(ISO.afterMonths x.acquired 12).valid ||
      (ISO.afterMonths x.acquired 12).stamp ≥ t.relinquished.stamp ||
      !t.relinquished.valid2025 || !t.received.valid2025 || !t.dueWithExtension.valid ||
      t.relinquished.stamp > t.received.stamp || t.dueWithExtension.year != 2026 ||
      t.verifiedIdentification.any (fun d => !d.valid || d.stamp < t.relinquished.stamp) ||
      x.amounts.replacementValue == 0 then throw "Check completed 2025 exchange dates, return due date, basis and value"
  let ok := qualifies ⟨true,true,false,.investment,.investment,false,t⟩
  let r := compute x.amounts ok
  -- Form 3840, B, says all outbound qualifying exchanges. Follow
  -- the instruction for the exchange year even for a zero balance.
  let report := if ok && x.leavesCA then Form.exchange else Form.none
  let h := {b.household with longTermGains := r.recognized}
  let u ← Personal.calculate {x.before with base := {b with household := h}}
  return ⟨named t,receivedOnTime t,ok,r,report,if report == .none then 0 else r.deferred,u⟩

def exampleLand (i : Nat) : Land :=
  let name : Date := if i == 1 then ⟨2025,4,16⟩ else ⟨2025,4,15⟩
  ⟨Cases.baseline,⟨2015,9,15⟩,⟨⟨2025,3,1⟩,some name,⟨2025,6,30⟩,⟨2026,4,15⟩⟩,
    true,true,i != 2,⟨260000,40000,if i == 3 then 310000 else 200000⟩⟩

end TaxLaw.Disposition
