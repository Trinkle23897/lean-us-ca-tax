import TaxLaw.LiabilityInFormation
namespace TaxLaw.ExchangeGainLaw
open Lean
open Disposition (OwnStock Policy Book Class Economics)
deriving instance Repr, ToJson, FromJson for OwnStock,Policy,Class,Disposition.Obligation
/-- Empty output means this provision supplies no protection. Do
    not infer general loss deductibility or absence of other relief. -/
def own (ca : Bool) (x : OwnStock × Bool) :=
 if x.2 && x.1 != .outside then some (0, if ca then [24552,24553,24554] else [362]) else none
theorem same_corporation (ca : Bool) (x : OwnStock × Bool) (v : Option (Nat × List Nat)) :
 some (own ca x)=some v ↔
 (v.isSome ↔ x.2 ∧ x.1≠.outside) ∧
 ∀ n refs,v=some (n,refs) → n=0 ∧ refs=(if ca then [24552,24553,24554] else [362]) := by
 cases v with
 | none=>simp [own]
 | some p=>rcases p with ⟨n,rs⟩; simp [own];grind

inductive Security where
 | common | preferred (p : Reorg.Preferred) | other
 deriving Repr,ToJson,FromJson
def classed : Security → Class
 | .common=>.common
 | .preferred p=>if Reorg.nonqualified p then .nonqualified351g else .preferred
 | .other=>.other
structure Equity where
 original : Security
 substituted : Security
 sameIssuer : Bool
 terms : Economics
 deriving Repr,ToJson,FromJson
def receive (x : Equity) :=
 if Disposition.shareClass (classed x.original) (classed x.substituted) x.sameIssuer
 then some (Disposition.compute x.terms true) else none
def ProperBook (terms : Economics) (v : Book) :=
 v.realized=(terms.replacementValue:Int)+terms.netBoot-terms.allocatedBasisPlusCash ∧
 v.recognized=min (max 0 v.realized) terms.netBoot ∧
 v.recognized+v.deferred=v.realized ∧ (v.replacementBasis:Int)+v.deferred=terms.replacementValue
theorem each_kind (e : Economics) (b : Book) :
 Disposition.compute e true=b ↔ ProperBook e b := by
 rcases b with ⟨_,_,_,_⟩
 simp [Disposition.compute,ProperBook];omega
def InRule (P : Prop) (e : Economics) (v : Option Book) :=
 (v.isSome ↔ P) ∧ ∀ b,v=some b → ProperBook e b
theorem nonrecognition (q : Bool) (e : Economics) (v : Option Book) :
 (if q then some (Disposition.compute e true) else none)=v ↔ InRule q e v := by
 cases v <;> cases q <;>simp [InRule,each_kind]
theorem two_stock_classes (x : Equity) (v : Option Book) :
 some (receive x)=some v ↔
 InRule (x.sameIssuer ∧ classed x.original=classed x.substituted ∧
   (classed x.substituted=.common ∨ classed x.substituted=.preferred)) x.terms v := by
 rw [Option.some.injEq, receive,nonrecognition]
 simp [InRule,Disposition.shareClass];grind
def preferred (floating : Bool) : Equity :=
 let p:Reorg.Preferred:=⟨true,false,false,false,false,false,false,false⟩
 ⟨.preferred p,.preferred {p with rateTiedToInterestCommoditiesOrIndex:=floating},true,⟨40000,3000,30000⟩⟩

/-- §1037(b)(1) refers to a repealed provision. Keep price
    and the nontransferable ceiling; do not compute character
    at later recognition without resolving the stale reference. -/
abbrev Treasury := Book × Option Nat × Option Nat
def government (x : Disposition.Obligation) : Option (Option Treasury) :=
 if !x.surrenderedToUSChapter31BothWithRegulations then some none else
 if x.nontransferable454 && x.transferableBothAndOldIssuedAtLeastPar then none else
 let (z,price,ordinary,_):=Disposition.treasury x
 some (some (z,price,ordinary))
theorem prices_and_ordinary_limit (x : Disposition.Obligation) (v : Option Treasury) :
 government x=some v ↔
 match v with
 | none=>¬x.surrenderedToUSChapter31BothWithRegulations
 | some (b,p,n)=>x.surrenderedToUSChapter31BothWithRegulations ∧
    ¬(x.nontransferable454 ∧ x.transferableBothAndOldIssuedAtLeastPar) ∧ ProperBook x.e b ∧
    (if x.nontransferable454 then p=some (x.redemptionAtExchange+x.paidIn) ∧ n=some (x.redemptionAtExchange-x.oldIssue)
     else n=none ∧ p=(if x.transferableBothAndOldIssuedAtLeastPar then some (x.oldIssue+x.paidIn) else none)) := by
 cases v with
 | none=>simp [government,Disposition.treasury]
 | some v=>
   rcases v with ⟨b,p,n⟩
   have k:=each_kind x.e b
   cases t:x.nontransferable454 <;> cases u:x.transferableBothAndOldIssuedAtLeastPar <;>
     simp [government,t,u,Disposition.treasury] <;>grind
end TaxLaw.ExchangeGainLaw
