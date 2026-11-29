import TaxLaw.PotentialRecipients
namespace TaxLaw.SubSLaw
open Lean
/-- After the transition period. 26 CFR §1.1371-1. Cash, one
    payee and uniform basis. Positive balances, if any, of the
    two historical accounts. The ETSC and distribution qualification
    include any applicable legacy shareholder restriction. Numbers
    returned are numerators, all with the stated denominator. -/
structure OldCash where
 qualifiedDistribution481d : Bool
 historicAAA : Nat
 historicAccumulatedEP : Nat
 zeroEPResetPreviously : Bool
 availableAAA : Nat
 availableEP : Nat
 stock : Nat
 cashAmount : Nat
 deriving Repr,FromJson,ToJson
def weights (x : OldCash) :=
 if x.zeroEPResetPreviously || x.availableEP==0 then (1,0)
 else (x.historicAAA,x.historicAccumulatedEP)
structure CoveredCash where
 denominator : Nat
 dividendFromAccumulated : Nat
 basisRecovered : Nat
 gain : Nat
 residualUnder301 : Nat
 deriving Repr,DecidableEq,ToJson
def qualifiedDistribution (ca : Bool) (x : OldCash) :=
 !ca && x.qualifiedDistribution481d && x.availableAAA>0
def afterYears (ca : Bool) (x : OldCash) : Option CoveredCash :=
 let (a,p):=weights x
 let d:=a+p
 if !qualifiedDistribution ca x then some ⟨1,0,0,0,x.cashAmount⟩
 else if a==0 then none
 else
   let dividend:=min (x.availableEP*d) (x.cashAmount*p)
   let fromAAA:=min (x.availableAAA*d) (x.cashAmount*d-dividend)
   some ⟨d,dividend,min (x.stock*d) fromAAA,fromAAA-x.stock*d,x.cashAmount*d-dividend-fromAAA⟩
def OldAndNew (ca : Bool) (x : OldCash) (v : CoveredCash) :=
 let d:=v.denominator
 let div:=v.dividendFromAccumulated
 let k:=v.basisRecovered+v.gain
 (¬qualifiedDistribution ca x ∧ v=⟨1,0,0,0,x.cashAmount⟩) ∨
 (qualifiedDistribution ca x ∧ 0<(weights x).1 ∧ d=(weights x).1+(weights x).2 ∧
   div=min (x.availableEP*d) (x.cashAmount*(weights x).2) ∧
   k=min (x.availableAAA*d) (x.cashAmount*d-div) ∧
   v.basisRecovered=min (x.stock*d) k ∧ div+k+v.residualUnder301=x.cashAmount*d)
theorem historic_ratio_current_ceiling (ca : Bool) (x : OldCash) (v : CoveredCash) :
 afterYears ca x=some v ↔ OldAndNew ca x v := by
 rcases v with ⟨d,u,b,g,t⟩
 cases q:qualifiedDistribution ca x <;> simp [afterYears,OldAndNew,q]
 · grind
 · generalize weights x=w
   rcases w with ⟨a,p⟩
   have h:x.cashAmount*p≤x.cashAmount*(a+p):=Nat.mul_le_mul_left _ (by omega)
   by_cases h0:a=0
   · simp [h0]
   · by_cases z:d=a+p
     · subst d; simp [h0];omega
     · simp [z,h0];grind
def afterBooks (remaining : Nat) : OldCash :=
 ⟨true,50000,50000,false,36000,remaining,25000,44000⟩
end TaxLaw.SubSLaw
