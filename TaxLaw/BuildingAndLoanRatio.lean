import TaxLaw.HousingLoanAssets
namespace TaxLaw.DefinitionLaw
open Lean
inductive Interest19 where
 | regular | residual | consolidatedTier | lowerRegular
 deriving Repr,ToJson,FromJson
structure RemicHolding where
 category : Interest19
 amount : Nat
 directAndQualifyingIndirectInCommonScale : Nat
 deriving Repr,ToJson,FromJson
structure Assets19 where
 atOneScale : Nat
 otherHoldings : List (LoanAsset × Nat)
 remicHoldings : List RemicHolding
 earlierStagesAndTierAggregationVerified : Bool
 deriving Repr,ToJson,FromJson
def totalAsset (a : Assets19) :=
  (a.otherHoldings.map Prod.snd).sum+(a.remicHoldings.map RemicHolding.amount).sum
def goodDirect (a : Assets19) :=
  ((a.otherHoldings.filter (fun r => direct r.1)).map Prod.snd).sum
def eligibleAssets (a : Assets19) :=
  goodDirect a*a.atOneScale+(a.remicHoldings.map
    (fun r => r.amount*at95 r.directAndQualifyingIndirectInCommonScale a.atOneScale)).sum
def assetScale (a : Assets19) := a.atOneScale*totalAsset a
def availableTest (a : Assets19) :=
  a.earlierStagesAndTierAggregationVerified && a.atOneScale>0 && totalAsset a>0 &&
    a.remicHoldings.all (fun r => r.directAndQualifyingIndirectInCommonScale≤a.atOneScale)
def CheckedPools (a : Assets19) :=
  a.earlierStagesAndTierAggregationVerified ∧ a.atOneScale≠0 ∧ totalAsset a≠0 ∧
    ∀ r∈a.remicHoldings, r.directAndQualifyingIndirectInCommonScale≤a.atOneScale
theorem reviewed_shares (a : Assets19) : availableTest a=true ↔ CheckedPools a := by
 simp [availableTest,CheckedPools,and_assoc,Nat.pos_iff_ne_zero]
inductive SavingsBody where | domesticBuilding | domesticSavings | federalSavings | other
 deriving Repr,DecidableEq,ToJson,FromJson
structure Association19 where
 kind : SavingsBody
 supervisedAndExaminedByLaw : Bool
 acquiresPublicSavingsAndInvestsInLoansPrincipally : Bool
 atClose : Assets19
 electRegulatoryAverage : Bool
 yearAverageEstablished : Option Assets19
 deriving Repr,ToJson,FromJson
def period19 (q : Association19) :=
 if q.electRegulatoryAverage then q.yearAverageEstablished else some q.atClose
def suitableBody (q : Association19) :=
  q.kind != .other && q.supervisedAndExaminedByLaw && q.acquiresPublicSavingsAndInvestsInLoansPrincipally
def qualifies19 (q : Association19) : Option Bool :=
 if !suitableBody q then some false else do
  let a ← period19 q
  if !availableTest a then none else some (decide (3*assetScale a≤5*eligibleAssets a))
theorem whole_asset_threshold (q : Association19) (v : Bool) :
 qualifies19 q=some v ↔
    (¬suitableBody q ∧ v=false) ∨
    (q.kind≠.other ∧ q.supervisedAndExaminedByLaw ∧ q.acquiresPublicSavingsAndInvestsInLoansPrincipally ∧
       ∃ a, period19 q=some a ∧ CheckedPools a ∧ (v=true ↔ 100*eligibleAssets a≥60*assetScale a)) := by
 have h : suitableBody q=true ↔ q.kind≠.other ∧ q.supervisedAndExaminedByLaw ∧
        q.acquiresPublicSavingsAndInvestsInLoansPrincipally := by simp [suitableBody,and_assoc]
 cases b:suitableBody q <;> cases a:period19 q <;> simp [qualifies19,b,a,←reviewed_shares] <;>grind
def oneLender (interest : Nat) : Association19 :=
 let a:Assets19:=⟨100000,[(.cash,10),(.other,40)],[⟨.regular,50,interest⟩],true⟩
 ⟨.domesticBuilding,true,true,a,false,none⟩
end TaxLaw.DefinitionLaw
