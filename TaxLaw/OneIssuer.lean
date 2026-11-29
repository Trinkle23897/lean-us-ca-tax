import TaxLaw.ReinvestAndSell
namespace TaxLaw.Norms
open Lean
open QSBS

structure OneSale where
  lot : Nat
  stock : Stock
  additionsAfterIssue : Nat
  netProceeds : Nat
  deriving Repr,ToJson,FromJson
def measureIssue (x : OneSale) : IssueValue :=
  ⟨x.stock.issueBasisForLimit,0,x.additionsAfterIssue⟩

-- One issuer, one calendar-year return, cash acquisitions in the
-- 100% tier only. Established basis increases affect actual gain
-- but never expand the ten-times limb. No pass-through or hedge.
structure Pool where
  totalGains : Nat
  qualifiedGain : Nat
  qualifiedBasis : Nat
  deriving Repr,DecidableEq,ToJson
def includeLot (p : Pool) (x : OneSale) (qualifies : Bool) : Pool :=
  let g := x.stock.gain
  ⟨p.totalGains+g,p.qualifiedGain+(if qualifies then g else 0),
   p.qualifiedBasis+(if qualifies then allowedBasis (measureIssue x) else 0)⟩
def examineLot (p : Pool) (x : OneSale) : Except String Pool := do
  let s := x.stock
  checkDirect s
  if tier s.issued.stamp s.sold.stamp != .full || s.priorUsed != 0 ||
      s.acquisition != .money || x.netProceeds != s.gain+s.issueBasisForLimit+x.additionsAfterIssue then
    throw "Use original cash lots in a common 100% holding tier, with previous use only at issuer level. Reconcile all bases."
  return includeLot p x (← qualified s)

theorem order_irrelevant (p : Pool) (x y : OneSale) (a b : Bool) :
    includeLot (includeLot p x a) y b = includeLot (includeLot p y b) x a := by
  simp [includeLot,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
theorem disqualified_sale (p : Pool) (x : OneSale) :
    (includeLot p x false).qualifiedBasis = p.qualifiedBasis ∧
    (includeLot p x false).qualifiedGain = p.qualifiedGain ∧
    (includeLot p x false).totalGains = p.totalGains+x.stock.gain := by simp [includeLot]

def beforeUse2 (p : PastUse) (sep : Bool) :=
  ownUse2 p+(if sep then 0 else spouseUse2 p)
def afterUse (p : PastUse) (sep : Bool) (amount : Nat) :=
  if sep then {p with ownSeparate := p.ownSeparate+amount} else nextJoint p amount
theorem tracked_use (p : PastUse) (sep : Bool) (amount : Nat) :
    beforeUse2 (afterUse p sep amount) sep = beforeUse2 p sep+2*amount ∧
    spouseUse2 (afterUse p sep amount) = spouseUse2 p+(if sep then 0 else amount) := by
  cases sep <;> simp [beforeUse2,afterUse,ownUse2,spouseUse2,nextJoint] <;> omega

def excluded2 (p : Pool) (q : PastUse) (sep : Bool) :=
  min (cap2025x2 sep (beforeUse2 q sep) p.qualifiedBasis) (2*p.qualifiedGain)
def issuerBooks (p : Pool) (amount : Nat) :=
  Markets.dual (Markets.categorized true ((p.totalGains:Int)-amount))
               (Markets.categorized true p.totalGains)
theorem gain_reported_once (p : Pool) (q : PastUse) (sep : Bool) (used : Nat)
    (take : excluded2 p q sep = 2*used) (ok : p.qualifiedGain ≤ p.totalGains) :
    let books := issuerBooks p used
    0 ≤ books.federal.net ∧ books.federal.net + used = books.california.net ∧
    used ≤ p.qualifiedGain ∧
    (2*used ≤ limitDollars2 sep (beforeUse2 q sep) ∨ used ≤ 10*p.qualifiedBasis) := by
  unfold excluded2 cap2025x2 at take
  simp [issuerBooks,Markets.dual,Markets.categorized,Markets.Entry.net];omega
end TaxLaw.Norms
