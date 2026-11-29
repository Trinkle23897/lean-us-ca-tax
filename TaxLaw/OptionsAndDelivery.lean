import TaxLaw.DeferringTradingLosses
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (Call CallResult underlying nextStrike)
def anchor (c : Call) :=
 let spot:=underlying c
 let first:=nextStrike c spot
 if 90<c.expirationDays && 5000<c.strikeCents then nextStrike c first else first
def validCall (c : Call) :=
 anchor c>0 ∧ c.verifiedUnadjustedTermAtMostTwelveMonths ∧ c.expirationDays≤366 ∧
    c.strikeCents∈c.availableStrikesCents ∧ c.lastCloseCents>0
def threshold (c : Call) :=
 let v:=underlying c
 max (100*anchor c) (max (if v≤2500 then 85*v else 0) (if v≤15000 then 100*(v-1000) else 0))
theorem adjusted_benchmark (c : Call) (p : Nat) :
 Disposition.benchmark c=some p ↔ validCall c ∧ p=threshold c := by
 simp [Disposition.benchmark,validCall,threshold,anchor,Nat.mul_comm];grind
def coveredCall (c : Call) := Disposition.optionTerms c
def StrikeTerms (c : Call) (v : CallResult) :=
 validCall c ∧ v.priceCents=(if 11*c.lastCloseCents<10*c.openingCents then c.openingCents else c.lastCloseCents) ∧
 v.benchmarkHundredthsOfCent=threshold c ∧
 (v.qualified=true ↔ c.unitsOwnedOrAcquiredAtGrant ∧ c.approvedMarket ∧ 30<c.expirationDays ∧
    c.strikeCents*100≥threshold c ∧ ¬c.ordinaryOrDealerBusiness) ∧
 (v.suspendStockPeriod=true ↔ v.qualified ∧ c.strikeCents<v.priceCents) ∧
 (v.longOptionLoss=true ↔ v.suspendStockPeriod ∧ c.stockWouldBeLongWhenOptionLossRealized) ∧
 (v.outside263g=true ↔ v.qualified ∧ c.onlyOptionAndStockNoLargerStraddle) ∧
 (v.outside1092a=true ↔ v.outside263g ∧ (c.lossClosedThisYearGainLater → 30≤c.otherHeldAfterwardsDays246))
theorem qualification_and_loss (c : Call) (v : CallResult) :
 coveredCall c=some v ↔ StrikeTerms c v := by
 rcases v with ⟨a,b,d,e,f,g,h⟩
 have t:=adjusted_benchmark c
 unfold coveredCall Disposition.optionTerms
 cases w:Disposition.benchmark c
 · have contra:¬validCall c:=by
     intro k;have j:=(t _).mpr ⟨k,rfl⟩;rw [w] at j;cases j
   simp [StrikeTerms,contra]
 · have x:=(t _).mp w
   have equivalent (p q : Bool) : p=q ↔ (q=true ↔ p=true):=by cases p <;>cases q <;>simp
   simp only [StrikeTerms,x.1,x.2,true_and,Option.map_some,Option.some.injEq,
     Disposition.callEffects,Disposition.CallResult.mk.injEq]
   let ok:=Disposition.callTests c (threshold c)
   change (_=a ∧ _=b ∧ ok=d ∧ (ok && c.strikeCents<underlying c)=e ∧
        (_ && _)=f ∧ (ok && _)=g ∧ (_ && _)=h) ↔
        (a=underlying c ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
   have test:ok ↔ c.unitsOwnedOrAcquiredAtGrant ∧ c.approvedMarket ∧ 30<c.expirationDays ∧
      c.strikeCents*100≥threshold c ∧ ¬c.ordinaryOrDealerBusiness:=by simp [ok,Disposition.callTests,and_assoc]
   rw [←test]
   constructor
   · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩;simp [ok];grind
   · rintro ⟨rfl,rfl,dOK,eOK,fOK,gOK,hOK⟩
     have hd:ok=d:=(equivalent _ _).mpr dOK
     have he:(ok && c.strikeCents<underlying c)=e:=(equivalent _ _).mpr (by simp [hd,eOK])
     have hg:(ok && c.onlyOptionAndStockNoLargerStraddle)=g:=(equivalent _ _).mpr (by simp [hd,gOK])
     exact ⟨rfl,rfl,hd,he,(equivalent _ _).mpr (by simp [←he,fOK,ok]),hg,
         (equivalent _ _).mpr (by simp [←hg,hOK,ok];grind)⟩

def settlement (q : Bool × Bool × Nat × Nat) :=
 if q.1 && q.2.1 then some q.2.2 else none
theorem delivered_property (q : Bool × Bool × Nat × Nat) (v : Option (Nat × Nat)) :
 some (settlement q)=some v ↔ (v.isSome ↔ q.1 ∧ q.2.1) ∧ (v.isSome → v=some q.2.2) := by
 cases v <;>simp [settlement] <;>grind
-- Each election needs prior regulatory qualification. Return the
-- net offset before §1256, §1233(d) exception, and caps in tenths.
def mixedLimit (q : Bool × Bool × List Int) :=
 let n:=q.2.2.sum
 if q.1 then some (n,true,if q.2.1 then some (5*n.toNat,4*(-n).toNat) else none) else none
theorem cap_by_account (q : Bool × Bool × List Int) (v : Int × Bool × Option (Nat × Nat)) :
 mixedLimit q=some v ↔ q.1 ∧ v.1=q.2.2.sum ∧ v.2.1 ∧ (v.2.2.isSome ↔ q.2.1) ∧
  ∀ g l,v.2.2=some (g,l) → 2*g=10*v.1.toNat ∧ 5*l=20*(-v.1).toNat := by
 rcases v with ⟨n,b,_|⟨g,l⟩⟩ <;>simp [mixedLimit] <;>grind
end TaxLaw.ReplacementLaw
