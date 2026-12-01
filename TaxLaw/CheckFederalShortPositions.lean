import TaxLaw.StatutoryCheck
import TaxLaw.Procedure

namespace TaxLaw.CheckFederalShortPositions
open Lean StatutoryCheck

open California (Date)

inductive Instrument where
  | share | whenIssuedShare | convertibleDebt | stockInterestOrRight
  | security | whenIssuedSecurity | securityFuture
  | commodity (market : String) (deliveryYear deliveryMonth : Nat) (exchangeRules : Bool)
  | other
  deriving Repr, DecidableEq, ToJson, FromJson

def Instrument.dealerStock : Instrument → Bool
  | .share | .whenIssuedShare | .convertibleDebt | .stockInterestOrRight => true
  | _ => false

def Instrument.commodityFuture : Instrument → Bool
  | .commodity .. => true
  | _ => false

def Instrument.valid : Instrument → Bool
  | .commodity m y n _ => !m.isEmpty && y > 0 && 1 ≤ n && n ≤ 12
  | _ => true

-- The facts-and-circumstances link is required only when identity
-- does not follow from the same deliverable or a §1234B acquisition.
inductive Link where
  | sameProperty | futureToAcquireSame
  | differentProperty (substantiallyIdentical : Option Bool)
  deriving Repr, ToJson, FromJson

def Link.identity : Link → Option Bool
  | .differentProperty b => b
  | _ => some true

def comparable : Instrument → Instrument → Bool
  | .commodity _ y m board,.commodity _ t n rules => !(board || rules) || (y == t && m == n)
  | _,_ => true

def acrossMarkets : Instrument → Instrument → Bool
  | .commodity a y m _,.commodity b t n _ => a != b && y == t && m == n
  | _,_ => false

structure Arbitrage where
  exploitsCurrentPriceDifference : Bool
  sameOrRightToAcquireIdentical : Bool
  marked : Date
  firstPracticable : Date
  deriving Repr, ToJson, FromJson

def Arbitrage.valid (d : Date) (a : Arbitrage) :=
  a.marked.valid && a.firstPracticable.valid &&
    d.stamp ≤ a.marked.stamp && d.stamp ≤ a.firstPracticable.stamp

def identified (i : Instrument) (a : Option Arbitrage) :=
  i != .other && !i.commodityFuture && a.any (fun v =>
    v.exploitsCurrentPriceDifference && v.sameOrRightToAcquireIdentical &&
    v.marked.stamp ≤ v.firstPracticable.stamp)

-- Each homogeneous lot covers one disposition date. For a §1233(f)
-- entitlement enter the date the right arose, not later delivery.
structure Lot where
  id : Nat
  units : Nat
  acquired : Date
  holdingStartWithoutThisShort : Date
  disposed : Option Date
  spouse : Bool
  instrument : Instrument
  capital : Bool
  position1092b : Bool
  link : Link
  arbitrage : Option Arbitrage
  deriving Repr, ToJson, FromJson

def Lot.valid (l : Lot) :=
  l.units > 0 && l.acquired.valid && l.holdingStartWithoutThisShort.valid &&
    l.disposed.all (fun d => d.valid && d.stamp ≥ l.acquired.stamp) &&
    l.instrument.valid && l.arbitrage.all (Arbitrage.valid l.acquired) &&
    match l.link with
    | .futureToAcquireSame => l.instrument == .securityFuture
    | _ => true

inductive Owner where
  | entity | unmarried | married | separatedByDecree
  deriving Repr, DecidableEq, ToJson, FromJson

structure Scope where
  opened : Date
  property : Instrument
  units : Nat
  taxpayer : Owner
  dealer1236 : Bool
  position1092b : Bool
  businessHedgeCommodity : Bool
  arbitrage : Option Arbitrage
  holdings : List Lot
  deriving Repr, ToJson, FromJson

def Scope.valid (s : Scope) :=
  s.opened.valid && s.units > 0 && s.property.valid &&
    s.arbitrage.all (Arbitrage.valid s.opened) &&
    (s.holdings.map Lot.id).eraseDups.length == s.holdings.length &&
    s.holdings.all Lot.valid

def Scope.hedge (s : Scope) := s.property.commodityFuture && s.businessHedgeCommodity
def Scope.arbs (s : Scope) := s.opened.stamp > 19550812 && identified s.property s.arbitrage

def held (s : Scope) (endDay : Date) (x : Lot) :=
  (!x.spouse || s.taxpayer == .married) && x.acquired.stamp ≤ endDay.stamp &&
    x.disposed.all (fun d => d.stamp ≥ s.opened.stamp)

def ownerDuring (s : Scope) (last : Date) (x : Lot) : Prop :=
  (x.spouse = true → s.taxpayer = .married) ∧
    (∀ d, x.disposed = some d → d.stamp ≥ s.opened.stamp) ∧ x.acquired.stamp ≤ last.stamp

theorem attribution (s : Scope) (d : Date) (x : Lot) :
    held s d x = true ↔ ownerDuring s d x := by
  cases h : x.disposed <;> simp [held,ownerDuring,h] <;> grind

-- Acquisitions after opening trigger (b) even if §1223 would
-- otherwise give the acquired property a long holding period.
def thresholdMonths (d : Date) :=
  if d.stamp > 19840622 && d.stamp < 19880101 then 6 else 12

def seasoned (s : Scope) (x : Lot) :=
  x.acquired.stamp ≤ s.opened.stamp &&
  (Procedure.months x.holdingStartWithoutThisShort (thresholdMonths x.acquired)).stamp < s.opened.stamp

def atRisk (s : Scope) (last : Date) (x : Lot) :=
  held s last x && x.capital && !x.position1092b && x.instrument != .other &&
    comparable s.property x.instrument

def matchLot (s : Scope) (last : Date) (x : Lot) :=
  if atRisk s last x then x.link.identity else some false

noncomputable def identical (s : Scope) (last : Date) (x : Lot) : Option Bool := by
  classical
  exact if x.instrument = .other ∨ x.position1092b ∨ ¬x.capital ∨
      comparable s.property x.instrument = false ∨ ¬ownerDuring s last x then some false
    else x.link.identity

theorem related_units (s : Scope) (last : Date) (x : Lot) :
    matchLot s last x = identical s last x := by
  simp only [matchLot,identical,atRisk,← attribution]
  grind

def commodityPair (s : Scope) (last : Date) (x : Lot) :=
  acrossMarkets s.property x.instrument && s.opened == x.acquired && x.disposed == some last

def arbAt (x : Lot) (d : Date) :=
  identified x.instrument x.arbitrage && x.acquired.stamp ≤ d.stamp &&
    x.disposed.all (fun u => d.stamp < u.stamp)

-- An arbitrage conversion right need not itself be substantially
-- identical. It counts under (f) for holding-period priority only.
def priority (s : Scope) (x : Lot) :=
  s.arbs && !x.spouse && held s s.opened x && x.capital && !x.position1092b && arbAt x s.opened

def dealerRule (s : Scope) (last : Date) :=
  s.dealer1236 && s.property.dealerStock && s.opened.stamp > 19571231 &&
    civilDay last - civilDay s.opened > 20

theorem dealer_wait (s : Scope) (d : Date) :
    dealerRule s d = true ↔ s.opened.stamp > 19571231 ∧ s.dealer1236 ∧
      s.property.dealerStock ∧ civilDay s.opened + 20 < civilDay d := by
  simp [dealerRule]
  grind

end TaxLaw.CheckFederalShortPositions
