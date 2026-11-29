import TaxLaw.Capital

namespace TaxLaw.Trade
open California (Date)
open California.Statute (plusDays)
open Lean
/-! IRC §§1091, 1223(3), Rev. Rul. 2008-5 and RTC §§18031, 18151.
    One uniform, unhedged capital lot, no previous tacking and actual
    purchases only. Replacements retained, unused in any other match and
    listed by time of acquisition. Their eligibility, including substantial
    identity, is an independent fact. Amounts per share are exact cents. -/

def inWindow (sold bought : Date) : Bool :=
  if sold.stamp ≤ bought.stamp then bought.stamp ≤ (plusDays 30 sold).stamp
  else sold.stamp ≤ (plusDays 30 bought).stamp

structure Purchase where
  onDate : Date
  shares : Nat
  costPerShareCents : Nat
  substantiallyIdentical : Bool
  inOwnIra : Bool
  deriving Repr, FromJson, ToJson

structure Lot where
  acquired : Date
  sold : Date
  shares : Nat
  proceedsPerShareCents : Nat
  federalBasisPerShareCents : Nat
  caBasisPerShareCents : Nat
  reviewedFrom : Date
  reviewedThrough : Date
  completeUniformCapitalLot : Bool
  caFollowsIraTreatment : Bool
  purchases : List Purchase
  deriving Repr, FromJson, ToJson

def eligible (dealer ordinaryBusiness : Bool) (sold : Date) (p : Purchase) : Bool :=
  !(dealer && ordinaryBusiness) && p.substantiallyIdentical && inWindow sold p.onDate

structure Allocation where
  matched : Nat
  unpaired : Nat
  matchingTaxableBasisCents : Option Nat
  tackOldHoldingPeriod : Bool
  deferredCents : Nat
  iraDeniedCents : Nat
  deriving Repr, DecidableEq, ToJson

def allocate (matched loss : Nat) (p : Purchase) : Allocation :=
  let denied := matched * loss
  let taxable := matched > 0 && !p.inOwnIra
  ⟨matched,p.shares-matched, if taxable then some (matched * p.costPerShareCents + denied)
     else none,taxable,if p.inOwnIra then 0 else denied,if p.inOwnIra then denied else 0⟩

theorem ira_basis (m l : Nat) (p : Purchase) (ira : p.inOwnIra = true) :
    (allocate m l p).matchingTaxableBasisCents = none ∧ (allocate m l p).deferredCents = 0 ∧
      (allocate m l p).iraDeniedCents = m*l := by simp [allocate,ira]

def pairs (sold : Date) (loss : Nat) : List Purchase → Nat → List Allocation
  | [],_ => []
  | p::ps, left =>
    let m := if loss > 0 && eligible false false sold p then min left p.shares else 0
    allocate m loss p :: pairs sold loss ps (left-m)

def matched (xs : List Allocation) := (xs.map (·.matched)).sum
def denied (xs : List Allocation) := (xs.map (fun x => x.deferredCents + x.iraDeniedCents)).sum

theorem quantity (sold : Date) (loss : Nat) (ps : List Purchase) (left : Nat) :
    matched (pairs sold loss ps left) ≤ left := by
  induction ps generalizing left with
  | nil => simp [matched,pairs]
  | cons p ps ih =>
    let m := if loss > 0 && eligible false false sold p then min left p.shares else 0
    have le : m ≤ left := by unfold m; split <;> omega
    have h := ih (left-m)
    change m + matched (pairs sold loss ps (left-m)) ≤ left
    omega

theorem loss_allocation (sold : Date) (loss : Nat) (ps : List Purchase) (left : Nat) :
    denied (pairs sold loss ps left) = matched (pairs sold loss ps left)*loss := by
  induction ps generalizing left with
  | nil => simp [pairs,denied,matched]
  | cons p ps ih =>
    let m := if loss > 0 && eligible false false sold p then min left p.shares else 0
    let xs := pairs sold loss ps (left-m)
    have h : denied xs = matched xs * loss := ih _
    change ((allocate m loss p).deferredCents + (allocate m loss p).iraDeniedCents) +
      denied xs = (m + matched xs)*loss
    rw [h,Nat.add_mul]
    cases k : p.inOwnIra <;> simp [allocate,k]

structure Book where
  economicCents : Int
  deniedCents : Nat
  reportedCents : Int
  replacements : List Allocation
  deriving DecidableEq, Repr, ToJson

def book (lot : Lot) (basis : Nat) : Book :=
  let loss := basis - lot.proceedsPerShareCents
  let economic := (lot.shares*(lot.proceedsPerShareCents-basis) : Nat) -
     (↑(lot.shares*loss) : Int)
  let xs := pairs lot.sold loss lot.purchases lot.shares
  ⟨economic,denied xs,economic + denied xs,xs⟩

theorem cannot_create_gain (lot : Lot) (basis : Nat) (lost : lot.proceedsPerShareCents ≤ basis) :
    (book lot basis).economicCents ≤ (book lot basis).reportedCents ∧
      (book lot basis).reportedCents ≤ 0 := by
  let l := basis - lot.proceedsPerShareCents
  have h := Nat.mul_le_mul_right l (quantity lot.sold l lot.purchases lot.shares)
  rw [← loss_allocation] at h
  simp only [l] at h
  simp only [book,Nat.sub_eq_zero_of_le lost,Nat.mul_zero]
  omega

theorem never_bars_gain (lot : Lot) (basis : Nat) (gain : basis ≤ lot.proceedsPerShareCents) :
    (book lot basis).deniedCents = 0 := by
  simp [book,Nat.sub_eq_zero_of_le gain,loss_allocation]

structure Result where
  longTerm : Bool
  federal : Book
  california : Book
  deriving Repr, DecidableEq, ToJson

def validHistory (x : Lot) :=
  x.reviewedFrom.valid && x.reviewedThrough.valid &&
    (plusDays 30 x.reviewedFrom).stamp ≤ x.sold.stamp &&
    (plusDays 30 x.sold).stamp ≤ x.reviewedThrough.stamp

def ordered : List Purchase → Bool
  | [] | [_] => true
  | a::b::ps => a.onDate.stamp ≤ b.onDate.stamp && ordered (b::ps)

def calculate (x : Lot) : Except String Result := do
  if !x.completeUniformCapitalLot || x.shares == 0 || !x.sold.valid2025 || !x.acquired.valid ||
      !(ISO.afterMonths x.acquired 12).valid || x.acquired.stamp > x.sold.stamp then
    throw "Verify ordinary capital classification, identical AMT basis, uniform lot and sale date"
  if !validHistory x || !ordered x.purchases ||
      x.purchases.any (fun p => p.shares == 0 || !p.onDate.valid ||
        p.onDate.stamp < x.reviewedFrom.stamp || p.onDate.stamp > x.reviewedThrough.stamp ||
        (p.inOwnIra && !x.caFollowsIraTreatment)) then
    throw "Resolve both 30-day windows, purchase order, and California IRA treatment"
  let us := book x x.federalBasisPerShareCents
  let ca := book x x.caBasisPerShareCents
  if us.reportedCents % 100 != 0 || ca.reportedCents % 100 != 0 then
    throw "Review aggregation and rounding of fractional reportable dollars"
  return ⟨decide (x.sold.stamp > (ISO.afterMonths x.acquired 12).stamp),us,ca⟩

def includeTrade (b : Capital.SalesTotal) (r : Option Result) (ca : Bool) : Capital.SalesTotal :=
  match r with
  | none => b
  | some t =>
    let n := (if ca then t.california else t.federal).reportedCents / 100
    let add := fun (g : Capital.Gains) =>
      if t.longTerm then {g with long := g.long + n} else {g with short := g.short + n}
    {b with regular := add b.regular, alternative := add b.alternative}

end TaxLaw.Trade
