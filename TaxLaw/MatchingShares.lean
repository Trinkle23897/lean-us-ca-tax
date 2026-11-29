import TaxLaw.CountyForms
import TaxLaw.GainsLedger
import TaxLaw.Straddles
namespace TaxLaw.ReplacementLaw
open Lean
open California (Date)
open Trade (Allocation Purchase Book Lot)
-- 26 CFR 1.1091-1(b)-(e). The already matched PORTION of a
-- purchase is unavailable against any other disposition loss.
def unused (ps : List Purchase) (as : List Allocation) :=
 List.zipWith (fun (p : Purchase) a=>{p with shares:=(a:Allocation).unpaired}) ps as
def units (ps : List Purchase) (i : Nat) := ((ps[i]?).map (·.shares)).getD 0
def pairedAt (as : List Allocation) (i : Nat) := ((as[i]?).map (·.matched)).getD 0
def quota (d : Date) (loss : Nat) (p : Purchase) :=
 if loss>0 && Trade.eligible false false d p then p.shares else 0
def fill (d : Date) (loss : Nat) (ps : List Purchase) (left : Nat) :=
 Trade.pairs d loss ps left
theorem fill_once (d : Date) (loss : Nat) (ps : List Purchase) (left i : Nat) :
 let periods:=fill d loss ps left
 units (unused ps periods) i + pairedAt periods i = units ps i := by
 unfold fill
 induction ps generalizing left i with
 | nil=>simp [units,unused,pairedAt,Trade.pairs]
 | cons p ps ih=>
   cases i with
   | zero=>simp [units,unused,Trade.pairs,pairedAt,Trade.allocate];grind
   | succ n=>exact ih _ n
theorem purchases_in_order (d : Date) (loss : Nat) (ps : List Purchase) (left n : Nat) :
 Trade.matched ((fill d loss ps left).take n)=
   min left (((ps.take n).map (quota d loss)).sum) := by
 unfold fill
 induction ps generalizing n left with
 | nil=>simp [Trade.pairs,Trade.matched]
 | cons p ps ih=>
   cases n with
   | zero=>simp [Trade.matched]
   | succ k=>
     let m:=if loss>0 && Trade.eligible false false d p then min left p.shares else 0
     change m+Trade.matched ((Trade.pairs d loss ps (left-m)).take k)=
        min left (quota d loss p + ((ps.take k).map (quota d loss)).sum)
     rw [ih];unfold m quota;split <;>omega

structure SaleLeg where
 acquired : Date
 sold : Date
 shares : Nat
 proceedsPerUnitCents : Nat
 adjustedBasisPerUnitCents : Markets.Four Nat
 deriving Repr,ToJson,FromJson
def shareLot (s : SaleLeg) (ps : List Purchase) : Lot :=
 ⟨s.acquired,s.sold,s.shares,s.proceedsPerUnitCents,s.adjustedBasisPerUnitCents.federal,
   s.adjustedBasisPerUnitCents.california,s.acquired,s.sold,true,false,ps⟩
def firstLoss (basis : Markets.Four Nat → Nat) (s : SaleLeg) (ps : List Purchase) : Book :=
 Trade.book (shareLot s ps) (basis s.adjustedBasisPerUnitCents)
abbrev Line := Date × Bool × Book
structure Tape where
 row : List Line
 unusedByPurchase : List Nat
 deriving DecidableEq,Repr,ToJson
def trades (b : Markets.Four Nat → Nat) : List SaleLeg → List Purchase → Tape
 | [],ps=>⟨[],ps.map (·.shares)⟩
 | s::ss,ps=>
    let a:=firstLoss b s ps
    let rest:=trades b ss (unused ps a.replacements)
    ⟨(s.sold,Markets.laterYear s.acquired s.sold,a)::rest.row,rest.unusedByPurchase⟩
def sumUsed (t : Tape) (i : Nat) := (t.row.map (fun a=>pairedAt a.2.2.replacements i)).sum
def unpaired (t : Tape) (i : Nat) := (t.unusedByPurchase[i]?).getD 0
theorem never_twice (b : Markets.Four Nat → Nat) (xs : List SaleLeg) (ps : List Purchase) (i : Nat) :
 unpaired (trades b xs ps) i+sumUsed (trades b xs ps) i=units ps i := by
 induction xs generalizing ps with
 | nil=>simp [unpaired,sumUsed,units,trades]
 | cons s ss ih=>
   let ms:=(firstLoss b s ps).replacements
   have h:units (unused ps ms) i + pairedAt ms i = units ps i:=
     fill_once s.sold (b s.adjustedBasisPerUnitCents-s.proceedsPerUnitCents) ps s.shares i
   have g:=ih (unused ps ms)
   let t:=trades b ss (unused ps ms)
   change unpaired t i+(pairedAt ms i+sumUsed t i)=units ps i
   rw [←h,←g];dsimp only [t];omega
end TaxLaw.ReplacementLaw
