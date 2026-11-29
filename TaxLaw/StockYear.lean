import TaxLaw.ShareholderBasis

namespace TaxLaw.SmallFirm
open Lean SourceReading
open California (Date)

structure Schedule where
  beginYear : Date
  transfer : Date
  endYear : Date
  totalShares : Nat
  sellerShares : Nat
  sold : Nat
  earnedThroughTransfer : Nat
  laterEarned : Nat
  requestedTermination : Bool
  allAffectedAndCompanyConsented : Bool
  deriving Repr, FromJson, ToJson

def agreement (x : Schedule) :=
  x.requestedTermination && x.allAffectedAndCompanyConsented && x.sellerShares == x.sold

def validDates (x : Schedule) := x.beginYear.valid && x.transfer.valid && x.endYear.valid &&
  x.beginYear.stamp ≤ x.transfer.stamp && x.transfer.stamp < x.endYear.stamp &&
  civilDay x.endYear - civilDay x.beginYear < 366 &&
  0 < x.sold && x.sold ≤ x.sellerShares && x.sellerShares ≤ x.totalShares

structure Allocation where
  closeBooks : Bool
  firstDays : Nat
  lastDays : Nat
  continuing : Nat
  departing : Nat
  incoming : Nat
  deriving DecidableEq, Repr, ToJson

/-- Single transfer to a new owner. Keep one unaffected share,
    assign income pro rata and give any rounding remainder to
    the transferor. The transferor owns the stock on closing day. -/
def daysOf (x : Schedule) :=
  let t := x.earnedThroughTransfer+x.laterEarned
  let a := civilDay x.transfer-civilDay x.beginYear+1
  let b := civilDay x.endYear-civilDay x.transfer
  let affected := min t (DRD.ratio x.sellerShares x.totalShares t)
  let buyer := if agreement x then DRD.ratio x.sold x.totalShares x.laterEarned
    else DRD.ratio (b*x.sold) ((a+b)*x.totalShares) t
  Allocation.mk (agreement x) a b (t-affected) (affected-buyer) (min buyer affected)

def daily : Article "US:1377" := ⟨direct validDates daysOf⟩

theorem periods_conserve (x : Schedule) :
    let s := daysOf x
    s.continuing+s.departing+s.incoming = x.earnedThroughTransfer+x.laterEarned ∧
    s.continuing = (daysOf {x with requestedTermination := false}).continuing := by
  constructor
  · simp only [daysOf]; omega
  · rfl

def exampleSale (units : Nat) (elect := true) (year := 2025) : Schedule :=
  ⟨⟨year,1,6⟩,⟨year,7,24⟩,⟨year,12,31⟩,200,100,units,200000,520000,elect,true⟩

theorem regulations :
    daysOf (exampleSale 50 false 1997) = ⟨false,200,160,360000,280000,80000⟩ ∧
    daysOf (exampleSale 100 true 1997) = ⟨true,200,160,360000,100000,260000⟩ ∧
    daysOf (exampleSale 100 true 1997) = daysOf (exampleSale 100 true 2025) := by decide +kernel

def share (x : Schedule) : Except String Allocation := do
  if !validDates x || x.beginYear.year != 2025 then
    throw "Check a 2025 S year with one direct transfer to a new shareholder and nonnegative income"
  return daysOf x

inductive Determination where
  | none | federal1313orIRSAgreement | finalBoard | closingAgreement | finalFTBDisposition
  deriving DecidableEq

def established (ca : Bool) (event : Determination) :=
  event == .federal1313orIRSAgreement || (ca && event != .none)

def localDecision : Article "CA:23813" := ⟨direct (fun _ => true) (established true)⟩

/-- Time is in verified civil-day indices except for the separately
    computed one-year anniversary. -/
structure AfterS where
  lastDayOfS : Nat
  anniversary : Nat
  dueWithExtension : Nat
  optOutWithConsents : Bool
  date : Nat
  determination : Determination
  determinationDate : Nat
  wasTerminatedEarlier : Bool
  auditIncreasesRemaining : Nat
  aaaAvailable : Nat
  money : Nat
  stockBasis : Nat

def ordinaryWindow (x : AfterS) :=
  x.lastDayOfS < x.date && x.date ≤ max x.anniversary x.dueWithExtension

def specialWindow (ca : Bool) (x : AfterS) :=
  established ca x.determination && x.determinationDate ≤ x.date &&
    x.date < x.determinationDate+120 && x.lastDayOfS < x.date

def transition (ca : Bool) (x : AfterS) :=
  let early := ordinaryWindow x
  let separate := specialWindow ca x
  let losses := early || (separate && x.wasTerminatedEarlier)
  let available := if (early && !x.optOutWithConsents) || (separate && x.wasTerminatedEarlier)
    then x.aaaAvailable else if separate then min x.aaaAvailable x.auditIncreasesRemaining else 0
  let applied := min x.money available
  (losses,min applied x.stockBasis,applied-x.stockBasis,x.money-applied)

def transitionUS : Article "US:1371" := ⟨direct (fun _ => true) (transition false)⟩
def sameChoice : Article "CA:23806" := ⟨direct
  (fun q : Nat × Bool × Bool => q.1 ≥ 19980101 && !q.2.1) (fun q => (q.2.2,false))⟩

theorem audit_window (x : AfterS) (ca : Bool) (auditOnly : !x.wasTerminatedEarlier)
    (outside : ordinaryWindow x = false) :
    let r := transition ca x
    r.1 = false ∧ r.2.1+r.2.2.1 ≤ x.auditIncreasesRemaining ∧
      r.2.1+r.2.2.1+r.2.2.2 = x.money := by
  simp_all [transition]; split <;> omega

end TaxLaw.SmallFirm
