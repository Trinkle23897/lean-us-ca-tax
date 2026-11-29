import TaxLaw.SourceReading
import TaxLaw.BusinessDays

namespace TaxLaw.Reciprocal
open Lean SourceReading
open California (Date)

inductive Balance where
  | ordinary | corporateOverpayment | cUnderpaymentAfterApplicableDate | nettablePortion

/-- Annual rates in basis points. Federal inputs are the rounded
    short-term rate and the separate amount for the taxable period.
    Large-payment class assumes no notice/payment exceptions. -/
def federalRates (shortPercent dollars : Nat) : Balance → List (Nat × Nat)
  | .ordinary => [(dollars,100*(shortPercent+3))]
  | .corporateOverpayment =>
    [(min 10000 dollars,100*(shortPercent+2)),(dollars-10000,100*shortPercent+50)]
  | .cUnderpaymentAfterApplicableDate => [(dollars,100*(shortPercent + if dollars > 100000 then 5 else 3))]
  | .nettablePortion => [(dollars,0)]

def rates : Article "US:6621" := ⟨direct (fun _ => true)
  (fun i : Nat × Nat × Balance => federalRates i.1 i.2.1 i.2.2)⟩

set_option maxRecDepth 70000 in
theorem rates_split (s d : Nat) (x : Balance) :
    ((federalRates s d x).map Prod.fst).sum = d := by cases x <;> simp [federalRates] <;> omega

/-- For statutory daily compounding. Split on calendar-year and
    rate boundaries. Keep the fraction exact through all periods. -/
structure Span where
  days : Nat
  annualBP : Nat
  leap : Bool

def baseDays (s : Span) := 10000*(if s.leap then 366 else 365)

def growth : List Span → Nat × Nat
  | [] => (1,1)
  | s::ss =>
    let more := growth ss
    let k := baseDays s
    ((k+s.annualBP)^s.days*more.1,k^s.days*more.2)

def interestCents (principal : Nat) (periods : List Span) :=
  let (up,down) := growth periods
  (principal*(up-down)+down/2)/down

def compounds : Article "US:6622" := ⟨direct (fun x : Bool × Nat × List Span => !x.1)
  (fun x => interestCents x.2.1 x.2.2)⟩ -- x.1 is §6654 or §6655

theorem no_time (amount : Nat) : interestCents amount [] = 0 := by simp [interestCents,growth]

def corporateRefundRate (auctionBP : Nat) := 100*min 5 ((auctionBP+50)/100)
def rateCA (stamp : Nat) (corporateRefund : Bool) :=
  if stamp < 20250701 then (if corporateRefund then 500 else 800)
  else if corporateRefund then 400 else 700

structure StateDebt where
  date : Date
  corporateRefund : Bool
  extraLargeCorporateUnderpayment : Bool
  estimate19136or19142 : Bool

/-- FTB's published rates in 2025–26, compounded except for the
    estimated-tax additions. Last flag forbids §6621(d) netting. -/
def localRates : Article "CA:19521" := ⟨direct
  (fun d : StateDebt => d.date.valid && d.date.year ≥ 2025 && d.date.year ≤ 2026 &&
    !(d.extraLargeCorporateUnderpayment && (d.corporateRefund || d.estimate19136or19142)))
  (fun d => (rateCA d.date.stamp d.corporateRefund +
    (if d.extraLargeCorporateUnderpayment then 200 else 0), !d.estimate19136or19142,false))⟩

def interval (allowed paid : Date) :=
  allowed.valid && paid.valid && allowed.year ≥ 2025 && paid.year ≤ 2026 && allowed.stamp ≤ paid.stamp

def splitRate (a b cut : Nat) : List Span :=
  [⟨min b cut-a,800,false⟩,⟨b-max cut a,700,false⟩]

theorem dates_tiled (a b c : Nat) : ((splitRate a b c).map Span.days).sum = b-a := by
  simp only [splitRate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega

def chargeOnReversal (reversedDollars : Nat) (allowed paid : Date) :=
  interestCents (100*reversedDollars) (splitRate (Home.ordinal allowed) (Home.ordinal paid)
    (Home.ordinal ⟨2025,7,1⟩))

def interest : Article "CA:18009" :=
  ⟨direct (fun x : Nat × Date × Date => interval x.2.1 x.2.2)
    (fun x => chargeOnReversal x.1 x.2.1 x.2.2)⟩

end TaxLaw.Reciprocal
