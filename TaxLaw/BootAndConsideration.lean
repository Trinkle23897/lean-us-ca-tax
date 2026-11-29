import TaxLaw.RealtyOrPersonalty
namespace TaxLaw.ExchangeGainLaw
open Lean
open Disposition (Economics Book)
inductive Debt where
  | recourse (total allocated : Nat) (agreedExpected transferorReleased : Bool)
  | nonrecourse (total obligatedOnOther retainedAssetFMV : Nat)
  deriving Repr,ToJson,FromJson
def assumed : Debt → Option Nat
 | .recourse t n yes _=>if n≤t then some (if yes then n else 0) else none
 | .nonrecourse t n v=>if n≤t then some (t-min n v) else none
theorem amount_assumed (q : Debt) (x : Nat) :
 assumed q=some x ↔
 match q with
 | .recourse t n yes _=>n≤t ∧ (yes → x=n) ∧ (!yes → x=0)
 | .nonrecourse t n v=>n≤t ∧ x+min n v=t := by
 cases q <;> simp [assumed] <;>grind

/-- After splitting off any gain or loss on non-qualifying property
    given up, allocate liabilities and eligible expenses to ONE group.
    No §121 amount. Recapture, if any, is added separately. -/
structure Terms where
 newValue : Nat
 relinquishedBasis : Nat
 cashReceived : Nat
 otherReceived : Nat
 oldDebtAssumedByOther : Nat
 newDebtAssumedBySelf : Nat
 cashPaid : Nat
 otherGiven : Nat
 expenses : Nat
 deriving DecidableEq,Repr,ToJson,FromJson
def offset (q : Terms) := q.newDebtAssumedBySelf+q.cashPaid+q.otherGiven
def grossBoot (q : Terms) := q.cashReceived+q.otherReceived+(q.oldDebtAssumedByOther-offset q)
def lines (q : Terms) : Economics :=
 ⟨q.newValue,grossBoot q-q.expenses,
       q.relinquishedBasis+(q.expenses-grossBoot q)+(offset q-q.oldDebtAssumedByOther)⟩
def net (q : Terms) : Int :=
 (q.newValue:Int)+q.cashReceived+q.otherReceived+q.oldDebtAssumedByOther-
    q.newDebtAssumedBySelf-q.cashPaid-q.otherGiven-q.relinquishedBasis-q.expenses
def initial (x : Terms) := Disposition.compute (lines x) true
theorem expenses_used_once (x : Terms) : (initial x).realized=net x := by
 simp only [initial,Disposition.compute,lines,grossBoot,offset,net];omega

structure AfterCost where
 paper15 : Nat
 paper18 : Nat
 ordinary : Nat
 otherRecognized : Nat
 otherPropertyBasis : Nat
 disposition : Book
 deriving DecidableEq, Repr, ToJson
def fields (x : Terms) (recapture : Nat) : AfterCost :=
 let a:=initial x
 let bootGain:=a.recognized.toNat
 let n:=recapture-bootGain
 ⟨(lines x).netBoot,(lines x).allocatedBasisPlusCash,recapture,bootGain-recapture,x.otherReceived,
   {a with recognized:=a.recognized+n,deferred:=a.deferred-n,replacementBasis:=a.replacementBasis+n}⟩
def mixed (q : Terms × Nat) :=
 if q.2≤(net q.1).toNat then some (fields q.1 q.2) else none
def NoDoubleCount (x : Terms) (p : Nat) (v : AfterCost) :=
 let g:=v.disposition
 p≤(net x).toNat ∧ v.paper15=(lines x).netBoot ∧ v.paper18=(lines x).allocatedBasisPlusCash ∧
 v.ordinary=p ∧ v.otherPropertyBasis=x.otherReceived ∧
 g.realized=net x ∧ g.recognized=max (min (max 0 g.realized) v.paper15) p ∧
 g.recognized=v.otherRecognized+p ∧ g.deferred+g.recognized=g.realized ∧
 (g.replacementBasis:Int)+g.deferred=x.newValue
theorem net_plus_recovery (q : Terms × Nat) (v : AfterCost) :
 mixed q=some v ↔ NoDoubleCount q.1 q.2 v := by
 rcases q with ⟨x,p⟩
 have r:=expenses_used_once x
 have t:=Disposition.adjusted_identity (lines x) true
 change (initial x).recognized+(initial x).deferred=(initial x).realized ∧
        (initial x).replacementBasis+(initial x).deferred=(x.newValue:Int) at t
 have c:(initial x).recognized=min (max 0 (initial x).realized) (lines x).netBoot:=rfl
 rcases v with ⟨a,b,d,e,f,⟨h,i,j,k⟩⟩
 simp only [mixed,fields,NoDoubleCount]
 split <;> simp <;>omega

def taylor : Terms:=⟨250000,100000,40000,0,80000,150000,0,0,0⟩
def finley : Terms:=⟨220000,175000,0,0,150000,80000,40000,0,0⟩
theorem instructions8824 :
 mixed (taylor,0)=some ⟨40000,170000,0,40000,0,⟨120000,40000,80000,170000⟩⟩ ∧
 mixed (finley,0)=some ⟨30000,175000,0,30000,0,⟨75000,30000,45000,175000⟩⟩ ∧
 mixed (taylor,35000)=some ⟨40000,170000,35000,5000,0,⟨120000,40000,80000,170000⟩⟩ ∧
 mixed (taylor,50000)=some ⟨40000,170000,50000,0,0,⟨120000,50000,70000,180000⟩⟩ := by decide +kernel
end TaxLaw.ExchangeGainLaw
