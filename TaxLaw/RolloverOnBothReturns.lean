import TaxLaw.SixtyCalendarDays
namespace TaxLaw.StockExclusionLaw
open Lean
open QSBS (Stock)
open California (Date)
/-- Replacement shares are purchased for cash at original issue.
    Their §1202(c)(2) period covers ONLY their first six actual
    months. The §1202(c)(3) windows have to be verified separately. -/
structure Bought where
 day : Date
 cost : Nat
 atIssue : QSBS.Issuer
 groupMaximumBefore : Nat
 groupImmediatelyAfter : Nat
 reports : Bool
 operatingFirstSix : List QSBS.AssetPeriod
 coverageWithinFirstSix : Bool
 openingStockValue : Nat
 purchases : List QSBS.Purchase
 deriving Repr,FromJson,ToJson
def issuedStock (q : Bought) : Stock :=
 ⟨q.day,q.day,0,q.cost,0,.money,q.atIssue,q.groupMaximumBefore,q.groupImmediatelyAfter,
  q.reports,q.operatingFirstSix,q.coverageWithinFirstSix,q.openingStockValue,q.purchases,false,false⟩
def asBought (s : Stock) : Bought :=
 ⟨s.issued,s.issueBasisForLimit,s.atIssue,s.groupMaximumBefore,s.groupImmediatelyAfter,s.reportingAgreement,
   s.periods,s.periodsCoverSubstantiallyAll,s.openingValueBeforeRedemptions,s.purchases⟩
structure Reinvest where
 original : Stock
 next : Bought
 election : Bool
 wages : Nat
 singleResidentDirectCashEqualBasesNoAdjustments : Bool
 redemptionAndOtherConditionsResolvedForBoth : Bool
 deriving Repr,ToJson,FromJson

def details (x : Reinvest) (replacement : Bool) : Roll.Sale :=
 let s:=x.original
 ⟨s,s.issueBasisForLimit+s.gain,x.election,true,[⟨x.next.day,x.next.cost,0,some replacement⟩]⟩
def prerequisites (x : Reinvest) :=
 x.singleResidentDirectCashEqualBasesNoAdjustments && x.redemptionAndOtherConditionsResolvedForBoth &&
   x.original.sold.valid && x.original.sold.year==2025 && x.original.acquisition==.money && x.original.gain>0 && x.next.cost>0 &&
   x.next.day.valid && x.next.day.stamp≥x.original.sold.stamp && x.next.day.year≤2026 &&
   classOf x.original==.unavailable
def inputs (x : Reinvest) (q : Bool) (r : Bool) : Assets.GeneralRoll :=
 let p:=details x r
 ⟨true,false,q,x.election,Roll.moreThanSix x.original,true,p.amountRealized,x.original.gain,
    x.original.sold,p.purchases⟩
def expectation (x : Reinvest) (old newLot : Bool) := Roll.transfer (details x newLot) old
def readRoll (x : Reinvest) (b : Bool) :=
 Personal.calculate {worker x.wages with rollover?:=some (details x b)}
def consistent (x : Reinvest) (e : Roll.Result) (r : Personal.Output) :=
 checked x.wages e.federalGain e.californiaGain r && r.events.rollover? == some e

structure Rolled where
 originalQSBS : Bool
 replacementQSBS : Bool
 comparison : Roll.Result
 owner : Personal.Output
 deriving Repr,ToJson
def reinvest (x : Reinvest) : Except String Rolled := do
 if !prerequisites x then throw "Confirm both issuers, redemptions, periods, cash bases, and absence of competing exclusions."
 let some q:=qualified true x.original | throw "Review original lot qualifications."
 let some b:=qualified true (issuedStock x.next) | throw "Review the purchase and its first six months."
 let p:=expectation x q b
 let y ← readRoll x b
 if !consistent x p y then throw "Check both gains and carried basis and reconcile Form 8960."
 return ⟨q,b,p,y⟩
def JointResult (x : Reinvest) (r : Rolled) :=
 prerequisites x ∧ qualified true x.original=some r.originalQSBS ∧
 qualified true (issuedStock x.next)=some r.replacementQSBS ∧
 r.comparison=expectation x r.originalQSBS r.replacementQSBS ∧ readRoll x r.replacementQSBS=.ok r.owner ∧
 consistent x r.comparison r.owner
theorem reinvested (x : Reinvest) (r : Rolled) :
 reinvest x=.ok r ↔ JointResult x r := by
 constructor
 · intro h
   cases a:prerequisites x <;>simp [reinvest,a] at h
   · cases h
   cases e:qualified true x.original <;>simp [e] at h
   cases t:qualified true (issuedStock x.next) <;>simp [t] at h
   rename_i u c
   cases w:readRoll x c <;>simp only [w,Bind.bind,Except.bind] at h
   · cases h
   split at h
   · cases h
   cases h
   exact ⟨a,e,t,rfl,w,by grind⟩
 · rintro ⟨a,e,t,g,w,h⟩
   simp only [reinvest,a,Bool.not_true,Bool.false_eq_true,↓reduceIte,e,t,←g,w,Bind.bind,Except.bind,h]
   rfl
def renewed (day : Nat) : Reinvest :=
 let s:={Cases.startup ⟨2022,6,3⟩ with
     issueBasisForLimit:=40000,gain:=140000,groupImmediatelyAfter:=1040000,sold:=⟨2025,6,5⟩}
 ⟨s,asBought (afterRaise day),true,170000,true,true⟩
def newRound (day : Nat) := (reinvest (renewed day)).toOption.map fun r=>
 let u:=r.owner.federal.line
 let c:=r.owner.california
 (r.comparison.postponed,r.comparison.bases.map (fun z=>(z.federalBasis,z.stateBasis)),
    u.agi,c.worldAGI,u.niit,u.netTax,c.exemptionCredit,c.netTax)
end TaxLaw.StockExclusionLaw
