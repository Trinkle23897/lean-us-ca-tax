import TaxLaw.OneLimitPerIssuer
import TaxLaw.HedgedOwnership
namespace TaxLaw.StockExclusionLaw
open Lean
open Assets (Pass Entity Continuity Reorganization)
deriving instance Repr,FromJson,ToJson for Entity, Pass, Continuity, Reorganization
structure Via where
 facts : Pass
 time : Interval
 deriving Repr,ToJson,FromJson

def look (m : Bool) (q : Via) :=
 (percentage m q.time).map (fun p=>if p=0 then none else Assets.passthrough q.facts)
def named (x : Pass) := x.entity != .other && x.qsbsSaleWithHoldingAsIndividual && x.heldContinuouslyFromAcquisition
def passGain (x : Pass) := (min x.asIfOriginalInterest x.attributableGrossGain,x.proportionateBasis)
theorem cap_of_first_day (m : Bool) (q : Via) (v : Option (Nat × Nat)) :
 look m q=some v ↔ intervalOK q.time ∧
    v=(if named q.facts && table m q.time>0 then some (passGain q.facts) else none) := by
 rw [look,Option.map_eq_some_iff]
 simp only [rates_by_anniversary,named,passGain,Assets.passthrough]
 grind

inductive Event where
 | conversion (solelyConvertedSameQualifiedIssuer : Bool)
 | giftOrDeath
 | partner (qualifiedPassDisregardingRequiredPeriod : Bool)
 | other
 | replacement (otherwiseNotQualified : Bool) (facts : Reorganization)
 deriving Repr,ToJson,FromJson
def retain : Event → Continuity
 | .conversion b =>if b then .sameStockPeriod else .noSpecialTreatment
 | .giftOrDeath =>.sameMannerAndContinuousPeriod
 | .partner b =>Norms.continuingGift false false b
 | .other=>.noSpecialTreatment
 | .replacement b x=> if b then Assets.preserve x else .noSpecialTreatment

def OldStock : Event → Continuity → Prop
 | .conversion b,v=>v=if b then .sameStockPeriod else .noSpecialTreatment
 | .giftOrDeath,v=>v=.sameMannerAndContinuousPeriod
 | .partner b,v=>v=if b then .sameMannerAndContinuousPeriod else .noSpecialTreatment
 | .other,v=>v=.noSpecialTreatment
 | .replacement b x,v=>
   v=if b && x.priorQSBS && (x.stockExchange368 || x.stockExchange351 && x.controlsImmediately368c)
      then .oldDate (match x.previousFirstTransferCap with
            | some n=>some n | none=>if x.issuerQualifiedThen then none else some x.recognizedButForNonrecognition)
      else .noSpecialTreatment
theorem manner_date_and_gain (x : Event) (v : Continuity) :
 some (retain x)=some v ↔ OldStock x v := by
 cases x <;>simp [retain,Norms.continuingGift,OldStock,Assets.preserve] <;>try grind
def laterMerger (first : Option Nat) := Event.replacement true ⟨true,true,false,false,true,82000,first⟩

/-- §1202(j) applies to the same acts of a related person. This
    returns whether the bar is lifted and whether a deemed sale at
    first-day fair market value must be taken into account. -/
structure Offset where
 byOwnerOrCoveredRelative : Bool
 shortSubstantiallyIdentical : Bool
 putAtFixedPriceSubstantiallyIdentical : Bool
 otherRegulatedSubstantialRiskReduction : Bool
 firstHedge : Interval
 electFMV : Bool
 deriving Repr,ToJson,FromJson
def facesBar (o : Offset) :=
 o.byOwnerOrCoveredRelative && Norms.shortTest o.shortSubstantiallyIdentical
    o.putAtFixedPriceSubstantiallyIdentical o.otherRegulatedSubstantialRiskReduction
def position (v : Bool) (o : Offset) :=
 if !facesBar o then some (true,false) else
   (percentage v o.firstHedge).map fun r=>
      let b:= r>0 && o.electFMV
      (b,b)
theorem both_needed (m : Bool) (x : Offset) (v : Bool × Bool) :
 position m x=some v ↔
 (facesBar x → intervalOK x.firstHedge) ∧
 (v.1=true ↔ ¬facesBar x ∨ table m x.firstHedge>0 ∧ x.electFMV) ∧
 (v.2=true ↔ facesBar x ∧ v.1) := by
 rcases v with ⟨a,b⟩
 by_cases t:intervalOK x.firstHedge
 · have k:= (rates_by_anniversary m x.firstHedge _).mpr ⟨t,rfl⟩
   cases h:facesBar x <;>cases a <;>cases b <;>simp [position,h,t,k]
 · cases h:facesBar x <;>simp [position,h,t,percentage] <;>grind
def shared : Via := ⟨⟨.partnership,true,true,70000,32000,4500⟩,three 5⟩
def firstDay (n : Nat) : Offset := ⟨true,false,true,false,three n,true⟩
end TaxLaw.StockExclusionLaw
