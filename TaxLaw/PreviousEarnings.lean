import TaxLaw.TestedCompanies
namespace TaxLaw.Overseas
open Lean SourceReading

-- Limit to post-1962 property. Establish partial exceptions before
-- valuation. Special receivables override all (c)(2) exceptions but H.
def propertyNet (included specialReceivable : Bool) (basis debt otherExceptions h : Nat) :=
  if included || specialReceivable then basis - debt - h - (if specialReceivable then 0 else otherExceptions)
  else 0
/-- Dollar inputs after pro rata, liabilities and pre-CFC allowance.
    Quarter ends on or before last CFC day. No domestic §245A offset. -/
def deployed (quarters : List Nat) (firstPool applicable : Nat) :=
  min (DRD.ratio 1 quarters.length quarters.sum-firstPool) applicable
def domesticProperty : Article "US:956" :=
  ⟨direct (fun q : List Nat × Nat × Nat => q.1.length > 0 && q.1.length ≤ 4)
    (fun (qs,p,a) => deployed qs p a)⟩

-- Simple dollar CFC, no §962 election, single share class,
-- no legacy (c)(1)(B), competing groups, or tier issues. Order matters.
structure Pools where
  first : Nat
  second : Nat
  normal : Nat
  deriving DecidableEq, Repr, ToJson, FromJson
def Pools.total (p : Pools) := p.first+p.second+p.normal
def leftAfter (p : Pools) (cash : Nat) : Pools :=
  ⟨p.first-cash,p.second-(cash-p.first),p.normal-(cash-p.first-p.second)⟩
structure Moved where
  distributionExempt : Nat
  taxableDividend : Nat
  propertyAmount : Nat
  movedFromSecond : Nat
  new951BAmount : Nat  -- §951(a)(1)(B), not §951B
  closing : Pools
  deriving DecidableEq, Repr, ToJson
def orders (p : Pools) (cash : Nat) (quarters : List Nat) : Moved :=
  let q := leftAfter p cash
  let a := deployed quarters q.first (q.second+q.normal)
  let free := min cash (p.first+p.second)
  let move := min q.second a
  let added := a-move
  ⟨free,cash-free,a,move,added,⟨q.first+a,q.second-move,q.normal-added⟩⟩
def previouslyTaxed : Article "US:959" :=
  ⟨direct (fun q : Pools × Nat × List Nat =>
              q.2.1 ≤ q.1.total && q.2.2.length > 0 && q.2.2.length ≤ 4)
    (fun (p,cash,us) => orders p cash us)⟩
theorem no_double_earnings (p : Pools) (cash : Nat) (ends : List Nat)
    (h : cash ≤ p.total) :
    let z := orders p cash ends
    z.distributionExempt + z.taxableDividend = cash ∧
    z.movedFromSecond + z.new951BAmount = z.propertyAmount ∧
    z.closing.total + cash = p.total := by
  have bound := Nat.min_le_right (DRD.ratio 1 ends.length ends.sum-(leftAfter p cash).first)
                         ((leftAfter p cash).second+(leftAfter p cash).normal)
  simp only [orders,deployed,Pools.total,leftAfter] at *; omega

def basisIncrease (included : Nat) (paid962 : Option Nat) :=
  min included (paid962.getD included)
def lastBasis (opening included excluded : Nat) (paid962 : Option Nat) :=
  let stock := opening + basisIncrease included paid962
  (stock-excluded,excluded-stock)
def stockCost : Article "US:961" :=
  ⟨direct (fun _ : Nat × Nat × Nat × Option Nat => true)
    (fun (stock,v,free,t) => lastBasis stock v free t)⟩
theorem basis_never_lost (s v e : Nat) (chosen : Option Nat) :
    let x := lastBasis s v e chosen
    x.1 + e = s + basisIncrease v chosen + x.2 ∧ (x.1 = 0 ∨ x.2 = 0) := by
  simp only [lastBasis]; omega
end TaxLaw.Overseas
