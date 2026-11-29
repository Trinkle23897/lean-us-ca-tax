import TaxLaw.QualifiedTrade

namespace TaxLaw.QBI
open Lean TaxCode.Individual

structure Unit where
  key : Nat
  employee : Bool
  throughC : Bool
  tradeOrEligibleRental : Bool
  field : Field
  grossAll : Nat
  incidentToService : Nat
  portionToRelatedSSTB : Bool
  income : List Amount
  properWages : Nat
  daysAfterExtendedDeadline : Nat
  assets : List Asset
  deriving Repr, ToJson, FromJson

def rejected (u : Unit) := outside u.employee u.throughC u.tradeOrEligibleRental
def service (u : Unit) := sstb u.field u.grossAll u.incidentToService u.portionToRelatedSSTB

structure Block where
  /-- Form 8995-A columns can include an approved aggregation. -/
  businesses : List Unit
  aggregated : Option Together
  /-- Schedule D after allocating to qualified payments. -/
  patronIncome : Nat := 0
  patronWages : Nat := 0
  deriving Repr, FromJson, ToJson

def validBlock (g : Block) :=
  !g.businesses.isEmpty &&
    (if g.businesses.length == 1 then g.aggregated.isNone
     else g.aggregated.any (fun p => combine p (g.businesses.any service)) && !g.businesses.any rejected)
    && g.businesses.all (fun u => u.incidentToService ≤ u.grossAll &&
       u.assets.all (fun a => a.placed.valid && a.placed.year ≤ 2025 && a.daysUsed ≤ 365))

def taxPart (f : Filing) (before : Nat) (svc : Bool) (x : Int) : Int :=
  if svc then B.sstbShare f before x else x

structure Totals where
  members : List Nat
  allowedIncome : Int
  wages : Nat
  capital : Nat
  reduction : Nat
  deriving DecidableEq, Repr, ToJson

def reduction (income wages : Nat) := min ((income*9+50)/100) ((wages+1)/2)

def consolidate (f : Filing) (ti : Nat) (block : Block) : Totals :=
  let good := block.businesses.filter (!rejected ·)
  let alloc := taxPart f ti (good.any service)
  let amounts := good.flatMap Unit.income
  let pay := good.map (fun u => wages true u.daysAfterExtendedDeadline u.properWages)
  let props := (good.flatMap Unit.assets).map capital
  ⟨block.businesses.map Unit.key,alloc (amounts.map includeAmount).sum,
    (alloc pay.sum).toNat,(alloc props.sum).toNat,reduction block.patronIncome block.patronWages⟩

theorem threshold_zero (f : Filing) (before : Nat) (x : Int)
    (top : (before:Int) ≥ B.qbiThreshold f + B.qbiRange f) :
    taxPart f before true x = 0 ∧ taxPart f before false x = x := by
  have positive : B.qbiRange f > 0 := by cases f <;> decide
  simp [taxPart,B.sstbShare,show ¬(before:Int) ≤ B.qbiThreshold f by omega,
    show ¬(before:Int) < B.qbiThreshold f + B.qbiRange f by omega]

def positive : List Totals → Nat
  | [] => 0
  | a::xs => a.allowedIncome.toNat+positive xs
def negative : List Totals → Nat
  | [] => 0
  | a::xs => (-a.allowedIncome).toNat+negative xs

/-- Net the loss in proportion to positive QBI. Round cumulative
    shares half up in the declared Schedule C order, carrying the
    dollar residual forward. The explicit bounds keep every share
    within both the unassigned loss and that column's income. -/
def charge (overall used done total cur room rest : Nat) : Nat :=
  let cumulative := (overall*(done+cur)+total/2)/total
  min room (min cur (max (room-rest) (cumulative-used)))

structure Component where
  afterServiceExclusion : Totals
  lossAssigned : Nat
  positiveAfterLoss : Nat
  w2Used : Nat
  basisUsed : Nat
  afterWageAndProperty : Nat
  eligible : Nat
  deriving DecidableEq, Repr, ToJson

def column (f : Filing) (ti : Nat) (x : Totals) (loss : Nat) : Component :=
  let net := x.allowedIncome.toNat-loss
  let w := if net == 0 then 0 else x.wages
  let u := if net == 0 then 0 else x.capital
  let allowed := (B.qbiComponent f ti net w u).toNat
  ⟨x,loss,net,w,u,allowed,allowed-x.reduction⟩

def split (f : Filing) (ti total overall done room : Nat) : List Totals → List Component
  | [] => []
  | x::more =>
    let gross := x.allowedIncome.toNat
    let share := charge overall (overall-room) done total gross room (total-done-gross)
    column f ti x share :: split f ti total overall (done+gross) (room-share) more

theorem exactly_allocated (f : Filing) (ti grand done room amount : Nat) (xs : List Totals)
    (tot : grand = done + positive xs) (enough : room ≤ positive xs) :
    let rows := split f ti grand amount done room xs
    (rows.map Component.lossAssigned).sum = room ∧
      (rows.map Component.positiveAfterLoss).sum = positive xs-room := by
  induction xs generalizing done room with
  | nil => simp [positive] at enough; simp [split,positive,enough]
  | cons x tail rec =>
    let inc := x.allowedIncome.toNat
    let share := charge amount (amount-room) done grand inc room (grand-done-inc)
    have rem : grand = done+inc+positive tail := by simp only [positive] at tot; omega
    have limits : share ≤ room ∧ share ≤ inc ∧ room-share ≤ positive tail := by
      simp only [positive] at enough
      simp only [share,charge]
      omega
    have h := rec (done+inc) (room-share) rem limits.2.2
    let rest := split f ti grand amount (done+inc) (room-share) tail
    change (rest.map Component.lossAssigned).sum = _ ∧ (rest.map Component.positiveAfterLoss).sum = _ at h
    change share + (rest.map Component.lossAssigned).sum = room ∧
      inc - share + (rest.map Component.positiveAfterLoss).sum = inc+positive tail-room
    omega

theorem lost_wages (f : Filing) (ti used : Nat) (x : Totals) (no : x.allowedIncome.toNat ≤ used) :
    let c := column f ti x used
    c.w2Used = 0 ∧ c.basisUsed = 0 ∧ c.eligible = 0 := by
  simp [column,Nat.sub_eq_zero_of_le no,B.qbiComponent,B.qbiPhase,roundDollar]

end TaxLaw.QBI
