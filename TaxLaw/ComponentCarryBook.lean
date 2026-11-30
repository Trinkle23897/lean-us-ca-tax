import TaxLaw.EarnedBusinessCredits

namespace TaxLaw.BusinessCreditsLaw
open Lean
open ExpenseLaw (Baskets CreditSet IncomeLimit limit38 use38)

/-- Room after the senior components of §39(b). The three amounts
    are cumulative capacities, in Form 3800 Part II order. -/
structure PastRoom where
  year : Nat
  residual : Baskets
  deriving DecidableEq, Repr, ToJson, FromJson

/-- Calendar years under the same corporate rule as 2025. Earlier
    years, displacements and changes of filing status need a restored
    year-by-year computation before the remaining room can be supplied. -/
def roomBeforeBack (year : Nat) (l : IncomeLimit) (senior : Baskets) : Option PastRoom := do
  guard (year == 2023 || year == 2024)
  let used ← use38 (l,senior)
  let a := limit38 l .ordinary - used.ordinary
  let b := limit38 l .empowermentZone - used.ordinary - used.empowermentZone
  let c := limit38 l .specified - basketTotal used
  guard (a ≤ b && b ≤ c)
  return ⟨year,⟨a,b,c⟩⟩

def spendPast (amount : Nat) (r : PastRoom) : PastRoom :=
  let a := r.residual
  ⟨r.year,⟨a.ordinary-amount,a.empowermentZone-amount,a.specified-amount⟩⟩
def pastTarget (k : CreditSet) (r : PastRoom) : Target :=
  ⟨r.year,takeSet k r.residual,0,0,0⟩
def spendInYear (uses : List Allocation) (r : PastRoom) : PastRoom :=
  match uses.find? (·.year == r.year) with
  | none => r
  | some x => spendPast x.absorbed r

def validRooms (s : List PastRoom) :=
  (s.map PastRoom.year).eraseDups.length == s.length &&
  s.all (fun r => 2020 ≤ r.year && r.year < 2025 &&
    r.residual.ordinary ≤ r.residual.empowermentZone &&
    r.residual.empowermentZone ≤ r.residual.specified)

theorem room_spent_once (r : PastRoom) (earlier later : Nat)
    (ha : earlier ≤ r.residual.specified)
    (hb : later ≤ (spendPast earlier r).residual.specified) :
    earlier + later ≤ r.residual.specified ∧
    (spendPast later (spendPast earlier r)).residual.specified + earlier + later =
      r.residual.specified := by
  simp only [spendPast] at *
  omega

structure ComponentAccount where
  thisYear : UsedComponent
  usedInPast : List Allocation
  unapplied : Nat
  unverifiedBackYears : List Nat
  /-- Amount available for 2026 on a calendar-year return. A null
      means an earlier year is unverified or a later vintage owns it. -/
  forward2026 : Option Nat
  expiresAfter : Nat
  deriving DecidableEq, Repr, ToJson

def applyPast (x : UsedComponent) (targets : List Target) (pending : List Nat) : ComponentAccount :=
  let h : CarryHistory := ⟨asVintage x.lot x.applied,targets,true⟩
  let remaining := unabsorbed h
  let last := lastCarryYear h.vintage
  let forward :=
    if !pending.isEmpty || x.lot.origin > 2025 then none
    else some (if 2026 ≤ last then remaining else 0)
  ⟨x,accountedYears h,remaining,pending,forward,last⟩

theorem component_dollars_conserved (x : UsedComponent) (targets : List Target) (pending : List Nat)
    (ok : x.applied ≤ x.lot.dollars) :
    let a := applyPast x targets pending
    a.unapplied + totalAbsorbed a.usedInPast + a.thisYear.applied = x.lot.dollars := by
  dsimp only [applyPast]
  rw [no_lost_dollars,older_lots_keep_vintage]
  simp only [asVintage]
  omega

def openComponent (s : List PastRoom) (x : UsedComponent) : Option ComponentAccount := do
  if x.lot.origin != 2025 || x.applied == x.lot.dollars then
    return applyPast x [] []
  let vintage := asVintage x.lot x.applied
  let years := (availableYears vintage).filter (· < 2025)
  if s.isEmpty then return applyPast x [] years
  let rooms ← years.mapM fun y => s.find? (·.year == y)
  let targets := rooms.map (pastTarget (setFor x.lot))
  guard (verifiedHistory ⟨vintage,targets,true⟩)
  return applyPast x targets []

def applyAcross : List PastRoom → List UsedComponent → Option (List ComponentAccount)
  | _, [] => some []
  | rooms, x::xs => do
    let first ← openComponent rooms x
    let next ← applyAcross (rooms.map (spendInYear first.usedInPast)) xs
    return first::next

structure CreditSchedule where
  accruals : List EarnedCredit
  /-- Credits independently determined and reported net of prior uses.
      Income already reflects all adjustments for these external lots. -/
  otherClaims : List CreditLot
  pastRooms : List PastRoom
  /-- Direct calendar-year amounts. Affiliated-employer aggregation,
      ownership, passive limits, recapture, elections, dates, senior
      uses, §40(e)(2) ordering, no duplicated costs and no displacement
      have been checked. Use only the second-generation portion of §40. -/
  taxpayerAndClaimsReconciled : Bool
  deriving Repr, ToJson, FromJson

-- A single consolidated annual statement per employer-wide cap.
def employerCodes (x : EarnedCredit) : List CreditSection :=
  match x with
  | .tips _ | .differential _ | .startup _ | .automatic _
  | .militarySpouse _ | .shop _ | .leave _ | .childcare _ | .access _ => [componentAsked x]
  | .employment _ => [.c51,.c1396]
  | _ => []

def verifiedIssues (q : CreditSchedule) : Option (List IssuedCredit) := do
  guard (q.taxpayerAndClaimsReconciled && validRooms q.pastRooms)
  let codes := q.accruals.flatMap employerCodes
  guard (codes.eraseDups.length == codes.length)
  guard (!q.otherClaims.any (fun x => x.origin == 2025 && codes.contains x.component))
  computedCredits q.accruals

structure BusinessLedger where
  claimed : Baskets
  used : Baskets
  accounts : List ComponentAccount
  deductionDisallowed : Nat
  basisDecrease : Nat
  income87 : Nat
  deriving DecidableEq, Repr, ToJson

def recordCredits (l : IncomeLimit) (q : CreditSchedule) (computed : List IssuedCredit)
    : Option BusinessLedger := do
  let lots := (computed.map IssuedCredit.lot ++ q.otherClaims).filter (·.dollars > 0)
  guard (lots.all validBusinessLot)
  let available := basketsOf lots
  let used ← use38 (l,available)
  let book ← applyAcross q.pastRooms (drawAll lots used)
  return ⟨available,used,book,deductionRestoredToIncome computed,propertyBasisDecrease computed,
    grossFuelInclusion computed⟩

def claimLedger (l : IncomeLimit) (q : CreditSchedule) : Option BusinessLedger := do
  let computed ← verifiedIssues q
  recordCredits l q computed

def sharingCarryback : CreditSchedule :=
  ⟨[],[currentLot .c45I 60, currentLot .c45Y 75, currentLot .c45B 100],
    (List.range' 2020 5).map (fun y => ⟨y,if y == 2024 then ⟨100,110,120⟩ else ⟨0,0,0⟩⟩),true⟩

def pastSummary (q : CreditSchedule) :=
  (claimLedger ⟨false,0,0,0,25000⟩ q).map (fun b =>
    b.accounts.map (fun a => (totalAbsorbed a.usedInPast,a.forward2026)))

theorem three_claims_share_one_return :
    pastSummary sharingCarryback = some [(60,some 0),(40,some 35),(20,some 80)] ∧
    pastSummary {sharingCarryback with pastRooms := []} = some [(0,none),(0,none),(0,none)] ∧
    pastSummary {sharingCarryback with pastRooms := sharingCarryback.pastRooms.drop 1} = none := by
  decide +kernel

end TaxLaw.BusinessCreditsLaw
