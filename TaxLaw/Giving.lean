import TaxLaw.Options

namespace TaxLaw.Giving
open California Lean
/-! 2025 Publication 526, Worksheet 2. Cash and one lot of readily
    valued, ordinary publicly traded shares donated outright to a 50%
    organization. No special ordinary-income reclassification, consideration,
    private foundation, restricted stock or incoming carryovers. -/

inductive Recipient where
  | public50
  | donorFund (sponsorAllowed exclusiveControlAcknowledged : Bool)
  deriving FromJson, ToJson, Repr

structure Shares where
  acquired : Date
  delivered : Date
  value : Nat
  basis : Nat
  publiclyQuotedCapitalAsset : Bool
  recipient : Recipient
  /-- Includes the required substance. Use the earliest applicable filing
      or extended due date across the two returns in this joint model. -/
  receivedAcknowledgment : Option Date
  filed : Date
  due : Date
  reports8283 : Bool
  electBasis : Bool
  deriving Repr, FromJson, ToJson

def timely (s : Shares) :=
  s.receivedAcknowledgment.any (fun d => d.valid && s.delivered.stamp ≤ d.stamp &&
    d.stamp ≤ min s.filed.stamp s.due.stamp)

def documented (s : Shares) :=
  (if s.value ≥ 250 then timely s else true) &&
  match s.recipient with
  | .public50 => true
  | .donorFund ok control => ok && control && timely s

theorem donor_control (s : Shares) (ok control : Bool) (h : s.recipient = .donorFund ok control) :
    documented s = true ↔ ok = true ∧ control = true ∧ timely s = true := by
  simp [documented,h]; grind

theorem timely_deadline (s : Shares) (d : Date) (received : s.receivedAcknowledgment = some d)
    (late : s.filed.stamp < d.stamp ∨ s.due.stamp < d.stamp) :
    timely s = false := by simp [timely, received]; grind

def byValue (s : Shares) :=
  s.delivered.stamp > (ISO.afterMonths s.acquired 12).stamp &&
  s.value > s.basis && !s.electBasis

def property (s : Shares) := if byValue s then s.value else min s.value s.basis

theorem valuation (s : Shares) :
    property s ≤ s.value ∧ (s.electBasis = true → property s ≤ s.basis) := by
  unfold property byValue; split <;> simp_all; omega

def validate (s : Shares) : Except String Unit := do
  if !s.delivered.valid2025 || !s.acquired.valid || !(ISO.afterMonths s.acquired 12).valid ||
      s.acquired.stamp > s.delivered.stamp || !s.filed.valid || !s.due.valid ||
      s.filed.stamp ≤ 20251231 || s.due.stamp ≤ 20251231 || !s.publiclyQuotedCapitalAsset then
    throw "Requires an outright gift of publicly traded capital shares and actual filing dates"
  if !documented s || (property s > 500 && !s.reports8283) then
    throw "Review contemporaneous acknowledgment, donor-fund control or Form 8283"

structure Allowed where
  cashUsed : Nat
  cashOverLimit : Nat
  propertyUsed : Nat
  propertyOverLimit : Nat
  deriving Repr, ToJson

/-- Only percentage-limit excesses. The taxpayer need not actually elect
    to itemize, and these amounts do not assert final carryover eligibility. -/
def amount (agi cash : Nat) (state : Bool) (s : Shares) : Allowed :=
  let half := (agi+1)/2
  let cashUsed := min cash (if state then half else (6*agi+5)/10)
  let room := half-cashUsed
  let maxShares := if byValue s then min room ((3*agi+5)/10) else room
  let allowed := min (property s) maxShares
  ⟨cashUsed, cash-cashUsed, allowed, property s-allowed⟩

theorem carry_partition (agi cash : Nat) (ca : Bool) (s : Shares) :
    let a := amount agi cash ca s
    a.cashUsed + a.cashOverLimit = cash ∧ a.propertyUsed + a.propertyOverLimit = property s ∧
    (byValue s = true → 10*a.propertyUsed ≤ 3*agi+5) := by
  simp only [amount]; split <;> simp_all <;> omega

theorem ca_limit (base cash : Nat) (s : Shares) :
    let ca := amount base cash true s
    let us := amount base cash false s
    ca.cashUsed + ca.propertyUsed ≤ (base+1)/2 ∧
      us.cashUsed + us.propertyUsed ≤ (6*base+5)/10 ∧
      us.propertyUsed = ca.propertyUsed := by
  simp only [amount, Bool.false_eq_true, ↓reduceIte]; split <;> omega

structure Both where
  federal : Allowed
  california : Allowed
  deriving Repr, ToJson

def compute (agi cash : Int) (s : Shares) : Both :=
  ⟨amount agi.toNat cash.toNat false s, amount agi.toNat cash.toNat true s⟩

end TaxLaw.Giving
