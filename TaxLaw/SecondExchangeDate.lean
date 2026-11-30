import TaxLaw.AssetsByAcquisitionDate
import TaxLaw.DeferredSaleByRelative
import TaxLaw.PoliciesAcrossStates

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open California (Date)
open ExchangeGainLaw (TwoYears Diminished)

-- One entry for each distinct date, containing all positions on that
-- date. The period cannot be suspended after it has already expired.
structure RiskOnDay where
  date : Date
  positions : List (Diminished × Bool)
  deriving Repr,ToJson,FromJson

structure RelativeExchange where
  dates : TwoYears
  sellerRelatedOwner : Bool
  sellerOriginalTaxpayer : Bool
  risk : List RiskOnDay
  allRiskDaysCovered : Bool
  deriving Repr,ToJson,FromJson

def riskTotal (e : RelativeExchange) : Nat :=
  let firstExpiry := civilDay (ISO.afterMonths e.dates.lastTransfer 24)
  e.risk.foldl (fun (n : Nat) d =>
    if ExchangeGainLaw.dayHeld d.positions && civilDay d.date < firstExpiry+n
    then n+1 else n) 0

def riskLedgerReady (e : RelativeExchange) :=
  e.allRiskDaysCovered && ExchangeGainLaw.stated e.dates &&
    e.dates.eitherDisposed == (e.sellerRelatedOwner || e.sellerOriginalTaxpayer) &&
    e.risk.all (fun d => d.date.valid && d.date.stamp ≥ e.dates.lastTransfer.stamp &&
                         d.date.stamp < e.dates.disposedOn.stamp) &&
    (e.risk.zip (e.risk.drop 1)).all (fun ab => ab.1.date.stamp < ab.2.date.stamp) &&
    e.dates.suspendedDays == riskTotal e

def secondDisposition (e : RelativeExchange) :=
  if riskLedgerReady e then ExchangeGainLaw.trace e.dates else none

theorem disposition_after_suspension (e : RelativeExchange) (d : Date) (amount : Int) :
    secondDisposition e = some (some (d,amount)) ↔
      riskLedgerReady e ∧ ExchangeGainLaw.Reverses e.dates ∧
        d = e.dates.disposedOn ∧ amount = e.dates.deferred := by
  have t := ExchangeGainLaw.gain_at_second_sale e.dates (some (d,amount))
  have h : riskLedgerReady e → ExchangeGainLaw.stated e.dates := by
    simp [riskLedgerReady]; grind
  unfold secondDisposition
  grind

def multiplePositions : RelativeExchange :=
  ⟨ExchangeGainLaw.secondYear 1,true,false,
    [⟨⟨2025,4,2⟩,[(.putHeld,true),(.anotherCanBuy,true)]⟩],true⟩
def expiredPositions : RelativeExchange :=
  {multiplePositions with dates := {ExchangeGainLaw.secondYear 0 with disposedOn:=⟨2025,4,4⟩}
                          risk := [⟨⟨2025,4,3⟩,[(.putHeld,true)]⟩]}

theorem risk_never_reopens :
    secondDisposition multiplePositions = some (some (⟨2025,4,3⟩,42000)) ∧
    secondDisposition expiredPositions = some none ∧
    secondDisposition {multiplePositions with risk:=multiplePositions.risk++multiplePositions.risk} = none := by
  decide +kernel

-- Either the initial single-group exchange or a subsequent related
-- disposal. Each uses a ledger for the event being tested.
inductive ExchangeStage where
  | initial (property : Disposition.Findings) (payments : ExchangeGainLaw.Terms)
    (recapture : Nat) (proportionateLookThrough761a : Bool)
  | later (sale : RelativeExchange)
  deriving Repr,ToJson,FromJson

def federalLikeKind (q : ExchangeStage) : List EstimateLine :=
  let early := match q with | .initial .. => true | _ => false
  let (f,terms,c,p) := match q with
    | .initial a b k m => (a,b,k,m)
    | _ => (ExchangeGainLaw.realEstate 15,ExchangeGainLaw.taylor,0,false)
  let e := match q with | .later t => t | _ => multiplePositions
  let t := f.calendar
  let ready := early && ExchangeGainLaw.dates t
  let v := ExchangeGainLaw.mixed (terms,c)
  let ok := ready && Disposition.qualifies f && v.isSome
  let book := (ExchangeGainLaw.fields terms c).disposition
  let a := e.dates
  let later := !early && riskLedgerReady e
  let atRisk := later && a.related && a.hadNonrecognition && a.eitherDisposed &&
    ExchangeGainLaw.elapsed a < ExchangeGainLaw.lengthDays a + riskTotal e
  let out := secondDisposition e
  let typed := fun (kind : Diminished) =>
    taxLine (later && e.risk.any (fun d => d.positions.contains (kind,true))) "Qualifying risk reduction."
  [[clause ok False (.signedDollars book.deferred)] ++
     missingEstimate (early && (!ready || v.isNone)) "Check dates, net consideration and ordinary recapture.",
   taxLine (ready && f.oldUse == .primarilyForSale) "Exclude property held primarily for sale.",
   taxLine (ready && (!Disposition.named t || !Disposition.receivedOnTime t)) "Outside like-kind treatment.",
   quarterDate ready (California.Statute.plusDays 45 t.relinquished),
   taxLine (ready && !Disposition.receivedOnTime t) "Receipt after the earlier deadline.",
   quarterDate ready (California.Statute.plusDays 180 t.relinquished),quarterDate ready t.dueWithExtension,
   baseLine (ok && book.realized ≥ 0) (min book.realized.toNat (ExchangeGainLaw.lines terms).netBoot),
   baseLine (ok && book.realized < 0) 0,
   baseLine ok book.replacementBasis ++ baseLine ok terms.otherReceived,
   taxLine (early && p) "Treat as a proportionate interest in each partnership asset and test separately.",
   taxLine atRisk "Test each disposition exception." ++
    missingEstimate (!early && !later) "Review related parties, dates and distinct covered risk days.",
   taxLine (later && a.related) "Related exchange.",
   taxLine (later && a.hadNonrecognition) "Prior gain or loss deferred.",
   taxLine atRisk "Disposal before the adjusted two-year expiry.",
   taxLine (atRisk && e.sellerRelatedOwner) "Related person disposed.",
   taxLine (atRisk && e.sellerOriginalTaxpayer) "Taxpayer disposed.",
   [clause (later && out.join.isSome) False (.signedDollars a.deferred)] ++ quarterDate (later && out.join.isSome) a.disposedOn,
   taxLine (atRisk && Disposition.protectedTransfer (ExchangeGainLaw.occurred a)) "Disregard disposition.",
   taxLine (atRisk && a.firstDeathBeforeSale) "After the first death.",
   taxLine (atRisk && a.involuntaryAndNoThreat) "Qualifying involuntary conversion without earlier threat.",
   taxLine (atRisk && a.secretaryApproval) "Absence of principal avoidance purpose established for both events.",
   taxLine (later && a.related) "Relationship under §267(b) or §707(b)(1).",
   taxLine (early && f.structureAvoids1031f) "Deny nonrecognition for avoidance structure.",
   [clause later False (.count (riskTotal e))],
   taxLine (later && riskTotal e > 0) "Suspend the period for distinct days of substantially reduced risk.",
   typed .putHeld,typed .anotherCanBuy,typed .shortOrOther,
   taxLine (early && f.crossesUSBorder) "Domestic and foreign land are different kinds."]

end TaxLaw.IncomeDeductionsLaw
