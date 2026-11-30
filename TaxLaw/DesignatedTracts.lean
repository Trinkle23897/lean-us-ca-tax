import TaxLaw.OpportunityReturn
import TaxLaw.MarketEntries

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)
open Markets (Fraction)

structure CensusPeriod where
  certified : Date
  officialLegacyTract : Bool
  puertoRico2017 : Bool
  stateOrPossession : Bool
  metro : Bool
  familyMedian : Nat
  referenceMedian : Nat
  poverty : Fraction
  decennialYear : Nat
  nominated : Date
  writtenNotice : Date
  received : Date
  nominationExtension : Bool
  considerationExtension : Bool
  stateLowIncomeTracts : Nat
  nominatedTotal : Nat
  actualOfficialCertification : Bool
  deriving Repr, ToJson, FromJson

-- RP 2026-14 §4.02 uses the next whole tract.
def censusCapacity (count : Nat) := if count < 100 then min count 25 else (count+3)/4

def selectionStart (c : CensusPeriod) : Date := ⟨c.decennialYear,7,1⟩
def nominationLast (c : CensusPeriod) :=
  California.Statute.plusDays (if c.nominationExtension then 119 else 89) (selectionStart c)
def decisionLast (c : CensusPeriod) :=
  California.Statute.plusDays (if c.considerationExtension then 59 else 29) c.received

def selectedCommunity (c : CensusPeriod) : Elections.Community :=
  let schedule := c.decennialYear ≥ 2026 && (c.decennialYear-2026)%10 == 0 &&
    c.nominated.valid && c.writtenNotice.valid && c.received.valid &&
    (selectionStart c).stamp ≤ c.nominated.stamp && c.nominated.stamp ≤ c.writtenNotice.stamp &&
    c.writtenNotice.stamp ≤ (nominationLast c).stamp && c.writtenNotice.stamp ≤ c.received.stamp &&
    c.received.stamp ≤ c.certified.stamp && c.certified.stamp ≤ (decisionLast c).stamp
  let cap := c.nominatedTotal>0 && c.nominatedTotal ≤ censusCapacity c.stateLowIncomeTracts
  let certificate := c.actualOfficialCertification && c.stateOrPossession
  ⟨c.certified,c.officialLegacyTract && certificate,c.familyMedian,c.referenceMedian,c.poverty,
    certificate && schedule && cap⟩

def validQozPeriod (x : CensusPeriod) : Option (Date × Date) := do
  let c := selectedCommunity x
  guard (c.designated.valid && Elections.newZoneEligible c)
  if c.designated.stamp ≤ 20250704 then
    guard (c.designated.year == 2018 || (x.puertoRico2017 && c.designated.stamp == 20171222))
    return (x.certified,⟨if x.puertoRico2017 then 2027 else 2028,12,31⟩)
  return (⟨x.certified.year+1,1,1⟩,⟨x.certified.year+10,12,31⟩)

def operativeTract (x : CensusPeriod) (d : Date) :=
  d.valid && (validQozPeriod x).any (fun p => p.1.stamp ≤ d.stamp && d.stamp ≤ p.2.stamp)

def designationRows (x : CensusPeriod) : TradeRows :=
  let o := validQozPeriod x
  let ok := o.isSome
  let (start,stop) := o.getD (x.certified,x.certified)
  let revised := x.certified.stamp>20250704
  let v := selectedCommunity x
  let low := revised && Elections.lowIncomeNew v
  let m := x.referenceMedian
  let q := x.poverty
  let first := low && 10*x.familyMedian ≤ 7*m
  let second := low && q.valid && 5*q.owned ≥ q.total && 4*x.familyMedian ≤ 5*m
  let amount := fun b => ratioIf b x.familyMedian m
  [[traceIf ok "Designated tract",checkIf (!ok) "Confirm official tract, dates, nomination and cap"],
   [traceIf (ok && revised) "Nominated, certified low-income tract"],
   [dateIf revised (nominationLast x)],[dateIf revised x.nominated],[dateIf revised x.writtenNotice],
   [dateIf (ok && revised) x.certified],[countIf (revised && (x.nominationExtension || x.considerationExtension)) 30],
   [dateIf (ok && x.puertoRico2017 && !revised) x.certified],
   [traceIf revised "Revised low-income test"],[traceIf low "Income or poverty route satisfied"],
   [amount first],[amount (first && !x.metro)],[amount (first && x.metro)],
   [traceIf second "Poverty with income ceiling"],[ratioIf second q.owned q.total],
   [amount second],[amount (second && !x.metro)],[amount (second && x.metro)],
   [dateIf revised (decisionLast x)],[dateIf revised (nominationLast x)],
   [dateIf revised (selectionStart x)],[dateIf (revised && x.decennialYear == 2026) (selectionStart x)],
   [dateIf (revised && x.decennialYear>2026) (selectionStart x)],
   [traceIf x.stateOrPossession "State includes US possessions"],
   [countIf (revised && x.stateLowIncomeTracts ≥ 100) (censusCapacity x.stateLowIncomeTracts)],
   [countIf (revised && x.stateLowIncomeTracts<100) (censusCapacity x.stateLowIncomeTracts)],
   [dateIf ok stop],[dateIf ok start]]

def designationExample (n : Nat) : CensusPeriod :=
  ⟨⟨2026,10,1⟩,false,false,true,true,70000,100000,⟨10,100⟩,2026,
    ⟨2026,9,14⟩,⟨2026,9,14⟩,⟨2026,9,14⟩,false,false,197,n,true⟩
def previousZone : CensusPeriod :=
  {(designationExample 50) with certified := ⟨2018,4,9⟩,officialLegacyTract := true}

set_option maxRecDepth 50000 in
theorem tract_count_rounds_up :
    validQozPeriod (designationExample 50) = some (⟨2027,1,1⟩,⟨2036,12,31⟩) ∧
    validQozPeriod (designationExample 51) = none ∧
    operativeTract {previousZone with familyMedian := 200000} ⟨2025,3,1⟩ = true :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
