import TaxLaw.ReplacementPropertyValues
namespace TaxLaw.ReplacementLaw
open Lean
open Rebuilding (Family Filed Policy Owner)
def residence (p : Policy) (o : Owner) : RealLaw.Sale :=
 ⟨if o.jointWithIdenticalOwnershipUseAndEligibility then .mfj else .single,under121 p o⟩
def claimHome (k : Bool) (p : Policy) (o : Owner) :=
 RealLaw.counts (Home.compute (under121 p o) k)
theorem right_dwelling (k : Bool) (p : Policy) (v : Rebuilding.Statement) (o : Owner)
   (h : p.mainHomeOwner=some o) (owner : OnPolicy p v) :
 RealLaw.exclusion k (residence p o)=some (claimHome k p o) ∧
 (claimHome k p o).excluded=(Rebuilding.settle k p).pooled.homeExcluded := by
 have s:=owner.1
 simp only [coveredPolicy,h,Option.all_some,Bool.and_eq_true,Rebuilding.ownerScope] at s
 have ok:(Home.validate (residence p o).residence (residence p o).filing).toOption.isSome:=s.2.2
 constructor
 · unfold RealLaw.exclusion
   cases a:(Home.validate (residence p o).residence (residence p o).filing).toOption
   · simp [a] at ok
   · rfl
 · simp [Rebuilding.settle,Rebuilding.proceeds,Rebuilding.relief,h,claimHome,under121,RealLaw.counts]

def CountyRecord (x : Family) (r : Filed) :=
 ∀ a,x.residenceInSameCounty=some a → ∃ b,
    r.replacementPropertyTax=some b ∧ b.section69Grant=(Conditional.assessment a).section69Grant ∧
    oneParcel a=some b.replacement ∧ ProtectedValue a b.replacement
theorem one_taxable_owner (x : Family) (r : Filed) (k : Rebuilding.combine x=.ok r) :
 OnPolicy x.damaged r.insurance ∧ CountyRecord x r := by
 obtain ⟨_,c,_,_,_,t,s,_⟩:=Rebuilding.all_three x r k
 refine ⟨(distribution_after_exclusion ..).mp (by simp [claimAmounts,t,Except.toOption]),?_⟩
 intro a g
 rw [g] at s
 unfold Rebuilding.appraise at s
 dsimp only at s
 split at s
 · cases s
 · cases h:Conditional.afterFire a <;> simp only [h,Bind.bind,Except.bind] at s
   · cases s
   · rename_i v
     have e:oneParcel a=some v.replacement:=by simp [oneParcel,h,Except.toOption]
     obtain ⟨z,_,l⟩:=(excess_and_cheaper ..).mp e
     have b:Conditional.assessment a=v:=Except.ok.inj (z.symm.trans h)
     exact ⟨v,(Except.ok.inj s).symm,by rw [b],e,l⟩

/-- The replacement price is an independent assessor's value
    in this example. Land and dwelling are valued immediately
    before the fire. Cost to rebuild is covered by insurance. -/
def replacedAt (price : Nat) : Family :=
 let x:=Rebuilding.burned false true
 let amt:Rebuilding.Policy:={x.damaged with reinvestment:=x.damaged.reinvestment.map fun b=>{b with actualCost:=price}}
 let assess:=x.residenceInSameCounty.map fun a=>{a with
   improvements:=⟨400000,400000,0,false⟩,portionsOfOneReplacement:=[⟨price,true,.similarGovernmentRestrictions⟩]}
 {x with damaged:=amt,residenceInSameCounty:=assess}
def costs (n : Nat) := (Rebuilding.combine (replacedAt n)).toOption.map fun a=>
 let k:=a.insurance.federal.pooled
 let p:=(a.replacementPropertyTax.bind (·.replacement))
 (k.homeExcluded,k.deferred,k.currentlyRecognized,a.federalNewHomeTaxBasis,a.owner.federal.line.netTax,a.owner.california.netTax,
   p.map (fun z=> (z.newBaseCents,z.basicAnnualCents)))
def twinHome := Rebuilding.combine
set_option maxHeartbeats 7500000 in
set_option synthInstance.maxSize 14000 in
set_option maxRecDepth 36000 in
theorem different_directions :
 costs 600000=some (250000,400000,50000,200000,20955,9705,some (30000000,300000)) ∧
 costs 650000=some (250000,450000,0,200000,13455,5056,some (35000000,350000)) ∧
 costs 650001=some (250000,450000,0,200001,13455,5056,some (35000100,350001)) := by decide +kernel
end TaxLaw.ReplacementLaw
