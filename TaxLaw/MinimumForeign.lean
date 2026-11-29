import TaxLaw.AdjustedBooks

namespace TaxLaw.Alt
open Lean SourceReading

structure OverseasGroup where
  domesticCorporationOrForeignUSBusiness : Bool
  foreignCorporation : Bool
  sameFinancialStatement : Bool
  foreignParent : Bool
  noCommonParent : Bool
  deemedForeignParentBySecretary : Bool

def foreignGroup (g : OverseasGroup) :=
  g.domesticCorporationOrForeignUSBusiness && g.foreignCorporation && g.sameFinancialStatement &&
    (g.foreignParent || (g.noCommonParent && g.deemedForeignParentBySecretary))

def released (ownershipChange sufficientBelowThreshold secretaryDetermination : Bool) :=
  (ownershipChange || sufficientBelowThreshold) && secretaryDetermination

theorem change_alone (changed consecutive : Bool) :
    released changed consecutive false = false := by simp [released]

def eligibleForeign (onStatements paidOrAccruedEligible901 : Bool) (share : Nat) :=
  if onStatements && paidOrAccruedEligible901 then share else 0

/-- Form 4626 Part IV. Carry after redeterminations, oldest first.
    Current-year eligible CFC tax uses the limitation first. -/
structure ForeignCredit where
  domestic : Bool
  parentEligible : Nat
  shareOfEligibleCFCTax : Nat
  old : List Nat
  deriving Repr, ToJson, FromJson

def consume : Nat → List Nat → List Nat
  | _,[] => []
  | limit,x::rest => (x-limit)::consume (limit-x) rest

theorem total_left (limit : Nat) (old : List Nat) :
    (consume limit old).sum = old.sum - limit := by
  induction old generalizing limit with
  | nil => simp [consume]
  | cons n rest ih => simp only [consume,List.sum_cons,ih]; omega

structure Credited where
  directTaxes : Nat
  ceiling : Nat
  current : Nat
  previous : Nat
  total : Nat
  expires : Nat
  next : List Nat
  deriving Repr, ToJson, DecidableEq

def credit59 (claim : Bool) (aggregate : Nat) (f : ForeignCredit) : Credited :=
  let p := if f.domestic && claim then f.parentEligible else 0
  let cap := if claim then (15*aggregate+50)/100 else 0
  let current := if claim then f.shareOfEligibleCFCTax else 0
  let used := min cap current
  let old := min (cap-used) f.old.sum
  let remaining := consume old f.old
  ⟨p,cap,used,old,p+used+old,remaining.headD 0,remaining.drop 1 ++ [current-used]⟩

theorem foreign_ceiling (claim : Bool) (gross : Nat) (x : ForeignCredit) :
    let y := credit59 claim gross x
    y.total ≤ y.directTaxes+y.ceiling ∧
      (claim = false → y.total = 0) ∧ (x.domestic = false → y.directTaxes = 0) := by
  cases claim <;> cases h : x.domestic <;> simp [credit59,h] <;> omega

theorem credit_balances (claim : Bool) (a : Nat) (x : ForeignCredit) :
    let y := credit59 claim a x
    y.current+y.previous+y.expires+y.next.sum =
      (if claim then x.shareOfEligibleCFCTax else 0) + x.old.sum := by
  have splitOff (xs : List Nat) : xs.headD 0 + (xs.drop 1).sum = xs.sum := by cases xs <;> simp
  let z := credit59 claim a x
  have h := splitOff (consume z.previous x.old)
  simp only [total_left] at h
  simp only [z,credit59,List.sum_append,List.sum_singleton] at *
  omega

inductive Special where
  | corp (group : Corp.Group) (excluded election : Bool) (aggregate : Nat) (credit : ForeignCredit)
  | expense (x : Spend)
  | foreignBasket (simplified : Bool) (netForeign regularForeign worldwide preCredit paid : Nat)

inductive Benefit where
  | company (subject : Bool) (foreign : Credited)
  | cost (deductions : Allocation)
  | noncorporate (foreignCredit : Nat)

def possible : Special → Bool
  | .corp _ _ _ _ f => f.old.length == 5
  | .expense x => costMayRun x
  | .foreignBasket _ _ _ worldwide _ _ => worldwide > 0

def section59 : Special → Benefit
  | .corp group barred choose n f =>
    let subject := eligible59 group barred
    .company subject (credit59 (subject && choose) n f)
  | .expense x => .cost (costYear x)
  | .foreignBasket e f r w tax paid => .noncorporate (amtFTC false e f r w tax paid)

def furtherRules : Article "US:59" := ⟨direct possible section59⟩

end TaxLaw.Alt
