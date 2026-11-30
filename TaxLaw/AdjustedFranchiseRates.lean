import TaxLaw.FranchiseHomeProceeds

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

-- Corporate overpayment percentages, from the FTB historical table.
-- For the first half of 2002 §19521(a)(1)(B) uses the ordinary rate.
def corporationThrough2024 : List (Nat × Nat) :=
  [(7,2),(2,1),(1,1),(1,2),(3,4),(5,5),(5,3),(2,0),
   (0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),
   (1,1),(2,2),(2,2),(0,0),(0,0),(2,5),(5,5)]
def publishedRateBP (d : Date) (corporateRefund : Bool) : Option Nat := do
  if !corporateRefund then return ← personalRateBP d
  guard (d.valid && 2002 ≤ d.year && d.year ≤ 2026)
  if d.year ≥ 2025 then return Reciprocal.rateCA d.stamp true
  let halves ← corporationThrough2024[d.year-2002]?
  return 100 * (if d.month < 7 then halves.1 else halves.2)

inductive RateSource where
  | published
  | federalShortTerm (year month basisPoints : Nat)
  | treasury13WeekAuction (year month : Nat) (firstAuction : Bool) (bondEquivalentBP : Nat)
  deriving Repr, ToJson, FromJson
def determinationMonth (d : Date) :=
  if d.month ≤ 6 then (d.year-1,7) else (d.year,1)
def observedBase (d : Date) (treasury : Bool) (s : RateSource) : Option Nat := do
  guard d.valid
  match s with
  | .published => publishedRateBP d treasury
  | .federalShortTerm year month bp =>
    guard (!treasury && determinationMonth d == (year,month))
    return 100*((bp+50)/100+3)
  | .treasury13WeekAuction year month first bp =>
    guard (treasury && first && determinationMonth d == (year,month))
    return Reciprocal.corporateRefundRate bp

inductive NoticeKind where
  | proposedDeficiency | noticeAndDemand | applicableNondeficiencyAssessment
  deriving Repr, DecidableEq, ToJson, FromJson
structure RateNotice where
  kind : NoticeKind
  issuedOrSent : Date
  withdrawn : Bool
  principalCents : Nat
  shownDueCents : Nat
  payment : Option (Date × Nat)
  deriving Repr, ToJson, FromJson
-- Compare the 30 days beginning on the notice date (§6621(c)(2)(B)(ii))
-- with payment through day 30 after mailing (FTB Notice 91-5).
def settledWithinThirty (dayThirtyIncluded : Bool) (n : RateNotice) :=
  n.payment.any fun (p,amt) =>
    p.valid && n.shownDueCents ≤ amt && n.issuedOrSent.stamp ≤ p.stamp &&
      civilDay p < civilDay n.issuedOrSent + (if dayThirtyIncluded then 31 else 30)
def countsForRate (day : Date) (dayThirtyIncluded : Bool) (n : RateNotice) :=
  n.issuedOrSent.valid && !n.withdrawn && !settledWithinThirty dayThirtyIncluded n &&
    (day.year < 1999 || n.principalCents > 10000000)
def earlierDay (a b : Date) := if a.stamp ≤ b.stamp then a else b
def earliestNotice (ns : List RateNotice) : Option Date :=
  ns.foldl (fun best n => some (earlierDay n.issuedOrSent (best.getD n.issuedOrSent))) none

inductive AccountType where
  | personal | corporation | cCorporation
  deriving Repr, DecidableEq, ToJson, FromJson
structure InterestDay where
  day : Date
  periodTaxUnderpaymentCents : Nat
  taxpayer : AccountType
  overpayment : Bool
  addition19136Or19142 : Bool
  methodReferenced : Bool
  samePeriodNotices : List RateNotice
  source : RateSource
  deriving Repr, ToJson, FromJson
def treasuryCase (t : InterestDay) :=
  t.day.stamp ≥ 20020701 && t.taxpayer != .personal && t.overpayment
def largeCase (t : InterestDay) :=
  !t.overpayment && !t.addition19136Or19142 && t.taxpayer == .cCorporation &&
    t.day.year ≥ 1992 && t.periodTaxUnderpaymentCents > 10000000
def applicableDay (t : InterestDay) (dayThirtyIncluded : Bool) :=
  (earliestNotice (t.samePeriodNotices.filter (countsForRate t.day dayThirtyIncluded))).map (California.Statute.plusDays 30)
def largeRate (t : InterestDay) (dayThirtyIncluded : Bool) :=
  largeCase t && (applicableDay t dayThirtyIncluded).any (fun d => d.stamp < t.day.stamp)
def adjustedRateBP (t : InterestDay) : Option Nat := do
  guard (!largeCase t || t.samePeriodNotices.all (fun n => n.issuedOrSent.valid &&
    n.payment.all (fun p => p.1.valid && n.issuedOrSent.stamp ≤ p.1.stamp)))
  let base ← observedBase t.day (treasuryCase t) t.source
  guard ((publishedRateBP t.day (treasuryCase t)).all (· == base))
  let extra := largeRate t false
  guard (extra == largeRate t true)
  return base + (if extra then 200 else 0)

def adjustedRateRows (src : String) (t : InterestDay) : Plan Effect :=
  let rate := adjustedRateBP t
  let day := applicableDay t false
  let settled := day == applicableDay t true
  let july := t.day.month ≥ 7
  let counts (k : NoticeKind) := largeCase t &&
    t.samePeriodNotices.any (fun n => n.kind == k && countsForRate t.day true n)
  ⟨src,[
    [clause rate.isSome False (.rate (rate.getD 0) 1),
     clause rate.isNone False (.review "Verify determination month, notices and agreement with the published §19521 rate.")],
    directRow (t.overpayment && t.taxpayer == .personal) "Apply the ordinary underpayment rate.",
    directRow (t.overpayment && t.taxpayer != .personal && !treasuryCase t) "Before July 2002 use the ordinary underpayment rate.",
    directRow (treasuryCase t) "Use the rounded 13-week bond-equivalent rate capped at 5%.",
    directRow (treasuryCase t && july) "Use the first January auction. Round to whole percent with ties up.",
    directRow (treasuryCase t && !july) "Use the first auction in July of the preceding year. Round to whole percent with ties up.",
    directRow t.day.valid "Determine the §6621 rate semiannually.",
    directRow july "January rate applies during July through December.",
    directRow (!july) "July rate applies during the following January through June.",
    [clause t.methodReferenced t.addition19136Or19142
      (.instruction "Compound daily for interest payable by the state or taxpayer or amounts determined by reference to it.")],
    directRow t.addition19136Or19142 "Exclude this estimated-tax addition from daily compounding.",
    directRow (rate.isSome && largeRate t false) "Increase the ordinary large corporate underpayment rate by two percentage points after the applicable date.",
    [clause (largeCase t && day.isSome && settled) False (.deadline (day.getD t.day)),
     clause (largeCase t && !settled) False (.review "Determine whether payment exactly 30 days after notice causes that notice to be disregarded.")],
    directRow (counts .proposedDeficiency) "Consider the issue date of the proposed deficiency assessment.",
    directRow (counts .noticeAndDemand) "Consider the notice and demand mailing date.",
    directRow (t.day.year ≥ 1992) "Within the operative corporate-interest period.",
    directRow (t.day.year ≥ 1999) "Disregard notices of at most $100,000 before interest, penalties or additions.",
    directRow true "Do not net underpayments and overpayments under IRC §6621(d)."]⟩
def corporateExample : InterestDay :=
  ⟨⟨2025,8,1⟩,10000001,.cCorporation,false,false,true,
   [⟨.noticeAndDemand,⟨2025,5,1⟩,false,10000000,10900000,none⟩,
    ⟨.proposedDeficiency,⟨2025,7,1⟩,false,10000001,10900001,none⟩],.published⟩
theorem large_after_day_thirty :
    adjustedRateBP corporateExample = some 900 ∧
    adjustedRateBP {corporateExample with day := ⟨2025,7,31⟩} = some 700 ∧
    adjustedRateBP {corporateExample with periodTaxUnderpaymentCents := 10000000} = some 700 :=
  by decide +kernel
theorem treasury_round_and_cap :
    observedBase ⟨2025,7,1⟩ true (.treasury13WeekAuction 2025 1 true 350) = some 400 ∧
    observedBase ⟨2025,7,1⟩ true (.treasury13WeekAuction 2025 1 true 555) = some 500 ∧
    observedBase ⟨2025,7,1⟩ true (.treasury13WeekAuction 2025 7 true 350) = none := by decide +kernel
def paidNoticeOn (day : Nat) : InterestDay :=
  {corporateExample with samePeriodNotices :=
   [⟨.proposedDeficiency,⟨2025,7,1⟩,false,10000001,10900001,some (⟨2025,7,day⟩,10900001)⟩]}
theorem competing_notice_clocks :
    adjustedRateBP (paidNoticeOn 30) = some 700 ∧
    adjustedRateBP (paidNoticeOn 31) = none ∧
    adjustedRateBP {(paidNoticeOn 31) with day := ⟨2025,7,31⟩} = some 700 := by decide +kernel
end TaxLaw.StateProcedureLaw
