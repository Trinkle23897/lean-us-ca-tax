import TaxLaw.TaxOnRecognizedInvestments
import TaxLaw.CompanyInOperation
namespace TaxLaw.StockExclusionLaw
open Lean
open QSBS (Stock Split Tier)
structure Holdings where
 first : Stock
 other : List Stock
 paidInAfterIssue : Nat
 singleIssuerNoOtherLotsCashOnlyAndSameBases : Bool
 deriving Repr,ToJson,FromJson

def lots (x : Holdings) := x.first::x.other
def atIssue (x : Holdings) := ((lots x).map Stock.issueBasisForLimit).sum
def profits (x : Holdings) := ((lots x).map Stock.gain).sum
def invested (x : Holdings) := atIssue x+x.paidInAfterIssue
def interval (s : Stock) : Interval := ⟨s.issued,s.sold,⟨2025,1,1⟩,true,false⟩
def classOf (s : Stock) := QSBS.tier s.issued.stamp s.sold.stamp
def saleFacts (x : Holdings) :=
 x.singleIssuerNoOtherLotsCashOnlyAndSameBases && (lots x).all fun s=>
   s.sold.valid2025 && s.issued.valid && s.issued.stamp<s.sold.stamp && s.acquisition==.money
def plausibleHistory (x : Holdings) (s : Stock) :=
 (lots x).all fun t=>s.issued.stamp ≤ t.issued.stamp ||
    max t.groupMaximumBefore t.groupImmediatelyAfter ≤ s.groupMaximumBefore
def oneRate (x : Holdings) :=
 classOf x.first != .unavailable && (lots x).all fun s=>
   plausibleHistory x s && s.priorUsed==x.first.priorUsed && classOf s==classOf x.first &&
   !s.empowermentZoneGain && !s.offsettingShortPosition && (qualified true s == some true) &&
   intervalOK (interval s) && s.issued.stamp + 50000 < s.sold.stamp
def cap (x : Holdings) := QSBS.oldLimit false x.first.priorUsed (atIssue x)
def splitSale (x : Holdings) :=
 QSBS.split (profits x) (cap x) (classOf x.first) (x.first.issued.stamp≤20100927)

/-- For an individual filing singly in 2025, direct cash stock,
    positive gains, one percentage, no special basis or tacking.
    "gain" in each item is after the actual adjusted basis. -/
structure Parts where
 proceeds : Nat
 adjustedBases : Nat
 originalAmount : Nat
 issuerLimit : Option Nat
 amountTakenIntoAccount : Nat
 excluded : Nat
 special28 : Nat
 other : Nat
 form6251Line2h : Nat
 deriving Repr,ToJson,DecidableEq

def withStock (x : Holdings) (s : Split) : Parts :=
 ⟨invested x+profits x,invested x,atIssue x,some (cap x),s.eligible,s.excluded,s.rate28,s.other,s.amtPreference⟩
def part (ca : Bool) (x : Holdings) : Parts :=
 if ca then ⟨invested x+profits x, invested x,atIssue x,none,0,0,0,profits x,0⟩
 else withStock x (splitSale x)
def annual (ca : Bool) (x : Holdings) :=
 if saleFacts x && (ca || oneRate x) then some (part ca x) else none
def Account (ca : Bool) (x : Holdings) (v : Parts) :=
 saleFacts x ∧ (¬ca → oneRate x) ∧
 v=part ca x ∧ v.excluded+v.special28+v.other=profits x ∧
 v.amountTakenIntoAccount=v.special28+v.excluded ∧
 v.amountTakenIntoAccount=(if ca then 0 else min (profits x) (max (10000000-x.first.priorUsed) (10*atIssue x))) ∧
 v.adjustedBases + v.special28+v.excluded+v.other = v.proceeds
theorem one_annual_limit (c : Bool) (x : Holdings) (v : Parts) :
 annual c x=some v ↔ Account c x v := by
 constructor
 · intro ok
   unfold annual at ok
   split at ok <;>try contradiction
   rename_i h
   cases Option.some.inj ok
   have h' : saleFacts x ∧ (¬c → oneRate x):=by simp at h;grind
   refine ⟨h'.1,h'.2,rfl,?_⟩
   cases c
   · have q:=h'.2 (by decide)
     have n : classOf x.first ≠ .unavailable:=by
       exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp q).1
     have b:=QSBS.balance (profits x) (cap x) (classOf x.first) (x.first.issued.stamp≤20100927)
     simp [part,withStock,splitSale,QSBS.split,n,cap,QSBS.oldLimit] at b ⊢;omega
   · simp [part]
 · rintro ⟨p,q,rfl,_⟩
   cases c <;> simp_all [annual]

theorem independent_ca (x : Holdings) (v : Parts) (u : annual false x=some v) :
 annual true x=some (part true x) ∧
 v.special28+v.other+v.excluded=(part true x).other := by
 obtain ⟨s,_,_,b,_⟩:=(one_annual_limit ..).mp u
 simp [annual,s,part];omega
theorem original_not_later (x : Holdings) (a : Nat) :
 cap {x with paidInAfterIssue:=a}=cap x ∧
 splitSale {x with paidInAfterIssue:=a}=splitSale x := ⟨rfl,rfl⟩

def raised (y m basis gain : Nat) : Stock :=
 {Cases.startup ⟨y,m,7⟩ with
    gain,issueBasisForLimit:=basis,priorUsed:=9800000,
    groupMaximumBefore:=1000000,groupImmediatelyAfter:=1000000+basis,
    periods:=[⟨.domesticC,false,100,0,[(.other,86)],0,true,4,10⟩]}
def twoLots (year : Nat) (later : Bool) : Holdings :=
 let a:=raised year 1 (if later then 20000 else 60000) 600000
 let b:={raised year 4 60000 600000 with
   groupMaximumBefore:=a.groupImmediatelyAfter,groupImmediatelyAfter:=a.groupImmediatelyAfter+60000}
 ⟨a,[b],if later then 40000 else 0,true⟩
end TaxLaw.StockExclusionLaw
