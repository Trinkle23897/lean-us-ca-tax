import TaxLaw.ReleasingTheBalance
namespace TaxLaw.BarrierLaw
open Lean
-- §1.469-1T(j): the joint loss pool does not merge the two
-- basis or risk limits. Keep the owners of a common activity
-- distinct even in the last year of a joint return.
structure SpousalCarry where
 jointLastYear : Bool
 jointNow : Bool
 lossFirst : Nat
 lossSecond : Nat
 creditFirst : Nat
 creditSecond : Nat
 attributableToThisActivityAndEachSpouse : Bool
 deriving Repr,FromJson,ToJson
def ofSpouse (x : SpousalCarry) :=
 if x.jointLastYear && !x.jointNow && x.attributableToThisActivityAndEachSpouse then
   some ((x.lossFirst,x.creditFirst),(x.lossSecond,x.creditSecond))
 else none
theorem owner_before_separation (x : SpousalCarry) (v : (Nat × Nat) × (Nat × Nat)) :
 ofSpouse x=some v ↔ x.jointLastYear ∧ ¬x.jointNow ∧ x.attributableToThisActivityAndEachSpouse ∧
 v.1.1=x.lossFirst ∧ v.1.2=x.creditFirst ∧ v.2.1=x.lossSecond ∧ v.2.2=x.creditSecond:=by
 rcases v with ⟨⟨a,b⟩,⟨c,d⟩⟩; simp [ofSpouse];grind

-- §1.469-1T(g)(5). The two hypothetical regular taxes have
-- been recomputed under §26(b) with the two prescribed reductions
-- of taxable income. Include other credits before their caps.
structure TaxAvailable where
 close : Bool
 personalService : Bool
 regularWithoutPassiveNet : Nat
 regularWithoutCombinedNet : Nat
 nonpassiveCreditsBeforeCaps : Nat
 passiveExcessCredit : Nat
 deriving Repr,FromJson,ToJson
def forActive (x : TaxAvailable) :=
 let room:=x.regularWithoutPassiveNet-x.regularWithoutCombinedNet-x.nonpassiveCreditsBeforeCaps
 let allowed:=Passive.corporateLossUsed x.close x.personalService room x.passiveExcessCredit
 (allowed,x.passiveExcessCredit-allowed)
theorem tax_on_active (x : TaxAvailable) (v : Nat × Nat) :
 some (forActive x)=some v ↔
 v.1+v.2=x.passiveExcessCredit ∧
 v.1=(if x.close ∧ ¬x.personalService then min x.passiveExcessCredit
       (x.regularWithoutPassiveNet-(x.regularWithoutCombinedNet+x.nonpassiveCreditsBeforeCaps))
   else 0) :=by
 cases v;simp [forActive,Passive.corporateLossUsed];grind
-- Exercises the published dollar results of (g)(4)(iii),
-- assuming the historic NOL was eligible for carryback there.
def oldReg (back : Nat) :=
 let allowed:=Passive.corporateLossUsed true false (20000-(back:Int)) (100000-60000)
 let held:=40000-allowed
 (held,(195000:Int)-195000-back+held)
theorem regulation_examples :
 oldReg 0=(20000,20000) ∧ oldReg 15000=(35000,20000) := by decide
theorem same_taxable (n : Nat) (v : Nat × Int) :
 some (oldReg n)=some v ↔
 v.1=20000+min n 20000 ∧ v.2=20000-(n-20000:Nat) := by
 cases v;simp [oldReg,Passive.corporateLossUsed];omega
end TaxLaw.BarrierLaw
