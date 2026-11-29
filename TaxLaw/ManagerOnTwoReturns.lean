import TaxLaw.RelatedOwnerTransfer
namespace TaxLaw.StockExclusionLaw
open Lean
structure Fees where
 interest : Service
 passedGains : List Amount
 wages : Nat
 onlyTheseDistributivePortfolioGains : Bool
 deriving Repr,ToJson,FromJson
def sums (f : Fees) := (totals f.passedGains 1).toNat
def converted (f : Fees) :=
 if api f.interest then shift (totals f.passedGains 1) (totals f.passedGains 3) else 0
def gainsFor (ca : Bool) (f : Fees) : Markets.Entry :=
 let n:=if ca then 0 else converted f
 {capital:=⟨n,(sums f:Int)-n⟩}
theorem capital_both (f : Fees) :
 (gainsFor true f).capital.long=(sums f:Int) ∧
 (gainsFor true f).capital.short=0 ∧
 0≤(gainsFor false f).capital.long ∧
 (gainsFor false f).capital.long+(gainsFor false f).capital.short=(gainsFor true f).capital.long := by
 have h:converted f≤sums f:=by simp [converted,shift,sums];grind
 simp [gainsFor];omega

def supported (q : Fees) :=
 q.onlyTheseDistributivePortfolioGains && q.interest.heldAnyTime &&
 q.interest.owner != .ordinaryCorporation && !q.passedGains.isEmpty &&
 q.passedGains.all (fun x=>good x && x.source==.shareOrDistribution && exceeds x 1 &&
     x.gain≥0 && x.lookThroughReductionIfOverThree==0)
def asPortfolio (q : Fees) :=
 Markets.passive (worker q.wages) (Markets.dual (gainsFor false q) (gainsFor true q))
structure Shifted where
 filedAsAPI : Bool
 federalShort : Nat
 federalLong : Nat
 stateGain : Nat
 owner : Personal.Output
 deriving Repr,ToJson
def applyAmounts (q : Fees) (r : Personal.Output) : Shifted :=
 ⟨api q.interest,converted q,sums q-converted q,sums q,r⟩
def proceed (q : Fees) (r : Personal.Output) :=
 checked q.wages (sums q) (sums q) r &&
 r.events.amounts.regular==(gainsFor false q).capital && r.events.stateAmounts.regular==(gainsFor true q).capital
def compensation (q : Fees) : Except String Shifted := do
 if !supported q then throw "Verify a resident return, distributed portfolio gains, holding periods and exclusion of other API items."
 let r ← asPortfolio q
 if !proceed q r then throw "Reconcile net gains on the two individual returns."
 return applyAmounts q r
def DualClassification (f : Fees) (r : Shifted) :=
 supported f ∧ asPortfolio f=.ok r.owner ∧ proceed f r.owner ∧
 r=applyAmounts f r.owner ∧ r.federalLong+r.federalShort=r.stateGain ∧
 (r.filedAsAPI=true ↔ Applies f.interest) ∧
 r.owner.federal.line.agi=r.owner.california.worldAGI
theorem only_character (f : Fees) (r : Shifted) :
 compensation f=.ok r ↔ DualClassification f r := by
 constructor
 · intro h
   cases t:supported f <;>simp [compensation,t] at h
   · cases h
   cases a:asPortfolio f <;>simp only [a,Bind.bind,Except.bind] at h
   · cases h
   rename_i p
   split at h
   · cases h
   have w:proceed f p:=by grind
   cases h
   refine ⟨t,a,w,rfl,?_,(status_despite_election ..).mp rfl,?_⟩
   · have h:converted f≤sums f:=by simp [converted,shift,sums];grind
     simp only [applyAmounts];omega
   · simp only [proceed,checked,Bool.and_eq_true,beq_iff_eq] at w
     exact w.1.1.1.1.trans w.1.1.1.2.symm
 · rintro ⟨s,a,p,t,_⟩
   simp only [compensation,s,a,p,Bool.not_true,Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind]
   rw [←t];rfl
def management (day : Nat) : Fees :=
 ⟨manager,[{apiItem .shareOrDistribution 30000 3 with last:=⟨2025,3,day⟩},
  apiItem .shareOrDistribution 30000 5],170000,true⟩
def managed (day : Nat) :=
 (compensation (management day)).toOption.map fun r=>
    (r.federalShort,r.federalLong,r.owner.federal.line.niit,r.owner.federal.line.netTax,r.owner.california.netTax)
theorem third_year_transfer :
 managed 5=some (30000,30000,1140,42707,17145) ∧
 managed 6=some (0,60000,1140,40007,17145) := by
 set_option synthInstance.maxSize 10000 in
 set_option maxRecDepth 30000 in
 set_option maxHeartbeats 4000000 in
 decide +kernel
end TaxLaw.StockExclusionLaw
