import TaxLaw.SubstitutedShares
namespace TaxLaw.DamageLaw
open Lean
structure OriginalLoss where
 investor : Ownership
 ledgers : Lookback
 issued : CapitalIssue
 basisAtIssue : Nat
 receivedForPropertyWithReferenceBasis : Bool
 propertyBasisBefore : Nat
 propertyFMVBefore : Nat
 subsequentIncrease : Nat
 netSale : Nat
 priorOrdinary1244 : Nat
 joint : Bool
 deriving Repr,FromJson,ToJson
def builtIn (x : OriginalLoss) :=
 if x.receivedForPropertyWithReferenceBasis then x.propertyBasisBefore-x.propertyFMVBefore else 0
def lossOnLot (x : OriginalLoss) := x.basisAtIssue+x.subsequentIncrease-x.netSale
def simpleBasis (x : OriginalLoss) :=
 builtIn x≤x.basisAtIssue && (x.subsequentIncrease==0 || builtIn x==0)
-- Reduced carried basis under §1.1244(d)-1, or increased
-- basis apportioned under §1.1244(d)-2. Round only at return.
def afterBasis (x : OriginalLoss) :=
 if x.subsequentIncrease==0 then (lossOnLot x-builtIn x,1)
 else (lossOnLot x*x.basisAtIssue,x.basisAtIssue+x.subsequentIncrease)
def qualifyExact (x : OriginalLoss) (f : Nat × Nat) :=
 let z:=afterBasis x
 let a:=if (carriedOn x.ledgers).2 then holderLimit (x.investor,lossOnLot x) else 0
 (a*z.1*f.1,lossOnLot x*z.2*f.2)
structure SplitLoss where
 tradeFor172 : Nat
 otherwiseCapital : Nat
 remainingYearlyCap : Nat
 exactBeforeAnnualLimit : Nat × Nat
 deriving Repr,ToJson,DecidableEq
def annualRoom (x : OriginalLoss) := Markets.ordinaryLimit x.joint-x.priorOrdinary1244
def divideLot (x : OriginalLoss) (f : Nat × Nat) : SplitLoss :=
 let p:=qualifyExact x f
 let allowed:=min (lossOnLot x) (min (annualRoom x) (DRD.ratio p.1 p.2 1))
 ⟨allowed,lossOnLot x-allowed,annualRoom x-allowed,p⟩
def assigned (x : OriginalLoss) :=
 if simpleBasis x && lossOnLot x>0 && x.priorOrdinary1244≤Markets.ordinaryLimit x.joint
 then (portion x.issued).map (divideLot x) else none
def ShareTreatment (x : OriginalLoss) (v : SplitLoss) : Prop :=
 simpleBasis x ∧ lossOnLot x>0 ∧ x.priorOrdinary1244≤Markets.ordinaryLimit x.joint ∧
 ∃ f, Allocation x.issued f ∧ v.exactBeforeAnnualLimit=qualifyExact x f ∧
    v.tradeFor172=min (DRD.ratio v.exactBeforeAnnualLimit.1 v.exactBeforeAnnualLimit.2 1)
       (min (annualRoom x) (lossOnLot x)) ∧
    v.otherwiseCapital+v.tradeFor172=lossOnLot x ∧
    x.priorOrdinary1244+v.tradeFor172+v.remainingYearlyCap=Markets.ordinaryLimit x.joint
theorem trade_ceiling (x : OriginalLoss) (v : SplitLoss) :
 assigned x=some v ↔ ShareTreatment x v := by
 simp only [ShareTreatment,←transition_lot]
 cases z:portion x.issued <;>cases v <;>simp [assigned,z,divideLot,annualRoom] <;>grind
theorem valid_stock_fraction (x : OriginalLoss) (v : SplitLoss) (h : assigned x=some v) :
 0<v.exactBeforeAnnualLimit.2 := by
 obtain ⟨_,t,_,f,e,s,_⟩:=(trade_ceiling x v).mp h
 rw [s]
 have d: 0<(afterBasis x).2:=by simp [afterBasis];split <;>omega
 exact Nat.mul_pos (Nat.mul_pos t d) (allocation_positive _ f ((transition_lot _ f).mpr e)).1
def stockExample (c : Option Bool) : OriginalLoss :=
 ⟨holds .directOrQualifyingSuccessor,newCompany 30001,regIssue c,60000,false,0,0,0,10000,0,false⟩
def shareInFirm (p : Route) : OriginalLoss :=
 {stockExample (some true) with investor:=holds p}
def originalOrLate (late : Bool) : OriginalLoss :=
 let z:=(Markets.contributionLoss late).stock.federal
 {stockExample (some true) with
   basisAtIssue:=z.initialBasis,netSale:=z.netSale,
   subsequentIncrease:=z.laterCapital,receivedForPropertyWithReferenceBasis:=!late,
   propertyBasisBefore:=1000,propertyFMVBefore:=250}
theorem match_market_examples :
 (assigned (originalOrLate false)).map SplitLoss.tradeFor172=some 50 ∧
 (assigned (originalOrLate true)).map SplitLoss.tradeFor172=some 2500 ∧
 (assigned (stockExample none)).map SplitLoss.tradeFor172=some 40000 := by decide +kernel
end TaxLaw.DamageLaw
