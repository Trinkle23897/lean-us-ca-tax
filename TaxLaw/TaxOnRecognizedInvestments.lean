import TaxLaw.WhoReceivesShares
import TaxLaw.InvestmentBranches
namespace TaxLaw.StockExclusionLaw
open Lean
open Investment (Subject Ledger Entry Item)
def includedAmount (x : Entry) : Int :=
 if x.taxed1401b then 0 else
 match x.item with
 | .distribution ..=>0
 | .receipt _ v b=>if b=.activeOrdinary then 0 else v
 | .business n b=>if b=.trading475 ∨ b=.passive469 then n else 0
 | .disposition g b=>if b=.activeOrdinary then 0 else g
 | .activeInterest g n=>
    if g=0 ∨ n=0 ∨ (g>0 ∧ n<0) ∨ (g<0 ∧ n>0) then 0
    else if g>0 then min g n else max g n
theorem receipts_and_exclusions (x : Entry) (v : Int) :
 some (Investment.income x)=some v ↔ v=includedAmount x := by
 rcases x with ⟨q,b⟩;cases q <;>simp [includedAmount,Investment.income,Investment.includible,Investment.lookThrough] <;>grind
def taxedAmount (s : Subject) (n : Nat) : Nat :=
 match s with
 | .filer f agi foreign denied =>min n (agi+max 0 ((foreign:Int)-denied)-PersonalLaw.personalLimit f).toNat
 | .estate agi distributed | .trust agi distributed false => min (n-distributed) (agi-15650).toNat
 | _=>0
theorem smaller_excess (s : Subject) (n : Nat) :
 Investment.due s n=(38*(taxedAmount s n:Int)+500)/1000 := by
 unfold Investment.due
 rw [PersonalLaw.rounding1411]
 cases s with
 | filer f g v d=>
   have t:TaxCode.Individual.A.niitThreshold f = (PersonalLaw.personalLimit f:Int):=by cases f <;> rfl
   have k:Investment.adjusted g v d = g+ max 0 ((v:Int)-d):=by unfold Investment.adjusted;omega
   simp [taxedAmount,Investment.base,Investment.exempt,k,t]
 | trust a b t=>cases t <;>simp [Investment.exempt,Investment.base,taxedAmount]
 | estate =>rfl
 | nonresidentAlien =>simp [Investment.exempt,taxedAmount]
 | other =>rfl

abbrev Return8960 := Subject × Ledger
def investment (x : Return8960) :=
 let n:=Investment.net x.2
 (n,Investment.due x.1 n)
theorem after_deductions (x : Return8960) (v : Nat × Int) :
 some (investment x)=some v ↔
   v.1=((x.2.entries.map includedAmount).sum-x.2.allowedAllocable).toNat ∧
   v.2=(38*(taxedAmount x.1 v.1:Int)+500)/1000 := by
 have e : Investment.income=includedAmount:=funext fun a=>(receipts_and_exclusions a _).mp rfl
 rcases v with ⟨n,t⟩; simp [investment,smaller_excess,Investment.net,e];grind

def simple8960 (wage gain : Nat) : Return8960 :=
 (.filer .single (wage+gain:Nat) 0 0, ⟨[⟨.disposition gain .investment,false⟩],0⟩)
theorem investment_only (wage g : Nat) :
 investment (simple8960 wage g) =
   (g,((38*(min g (wage+g-200000):Nat)+500:Int)/1000)) := by
 simp [investment,simple8960,Investment.net,Investment.income,Investment.includible,
       smaller_excess,taxedAmount,PersonalLaw.personalLimit] <;>omega
def bothSources : Ledger := ⟨[⟨.activeInterest 96000 4500,false⟩,⟨.receipt .interest 2100 .workingCapital,false⟩,
  ⟨.distribution .s401a 17000,false⟩,⟨.business 22000 .passive469,true⟩],600⟩
end TaxLaw.StockExclusionLaw
