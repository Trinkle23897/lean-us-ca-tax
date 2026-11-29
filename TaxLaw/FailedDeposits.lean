import TaxLaw.SecuritiesWrittenOff
namespace TaxLaw.DamageLaw
open Lean
open Disaster
inductive Relationship where
 | self | siblingIncludingHalf | spouse | auntOrUncle | nieceOrNephew
 | ancestor | linealDescendant | otherwise267b | none
 deriving Repr,FromJson,ToJson,DecidableEq
structure RelatedHolder where
 relationship : Relationship
 valueHeld : Nat
 outstandingValue : Nat
 officer : Bool
 deriving Repr,FromJson,ToJson
def barredHolder (r : RelatedHolder) :=
 r.relationship != .none && (r.officer || (r.outstandingValue>0 && 100*r.valueHeld≥r.outstandingValue))
inductive BankType where
 | section581 | section591 | creditUnion (protectedAsSpecified : Bool)
 | similar (chartered supervised : Bool) | other
 deriving Repr,FromJson,ToJson
def qualifiedDeposit : BankType → Bool
 | .section581 | .section591=>true | .other=>false
 | .creditUnion p=>p | .similar a b=>a && b
def eligibleCustomer (x : BankType × List RelatedHolder) :=
 qualifiedDeposit x.1 && !x.2.any barredHolder
theorem all_relations (x : BankType × List RelatedHolder) (v : Bool) :
 some (eligibleCustomer x)=some v ↔ (v ↔ qualifiedDeposit x.1 ∧
 ∀ r∈x.2,r.relationship≠.none → ¬r.officer ∧ (r.outstandingValue=0 ∨ 100*r.valueHeld<r.outstandingValue)) := by
 simp [eligibleCustomer,barredHolder,ExclusionLaw.sameAnswer v];grind
structure DepositElection where
 preliminary : Insolvency
 appliesToAllYearAtInstitution : Bool
 revoked : Bool
 secretaryConsented : Bool
 deriving Repr,FromJson,ToJson
def continues (s : DepositElection) :=
 s.appliesToAllYearAtInstitution && !(s.revoked && s.secretaryConsented)
def claimedDeposit (s : DepositElection) :=
 let result:=if continues s then electDeposit s.preliminary else .outside
 (result,result != .outside)
def hasDeposit (x : Insolvency) :=
 x.individual && x.depositAccountOrWithdrawableRepurchasableShare &&
 x.bank581institution591insuredOrStateProtectedCreditUnionOrCharteredSupervisedSimilar &&
 x.insolvencyOrBankruptcyLossEstimableAtClose && !x.onePercentOwnerOrOfficer && !x.relativeListedOr267bOfSuchOwnerOrOfficer
-- The second answer displaces §166 for the elected loss only.
-- "ordinary" classifies the loss before §67 and other limits.
theorem elect_only_once (s : DepositElection) (v : Classification × Bool) :
 some (claimedDeposit s)=some v ↔
 let x:=s.preliminary
 if (¬s.appliesToAllYearAtInstitution ∨ (s.revoked ∧ s.secretaryConsented)) ∨
    ¬hasDeposit x ∨ (x.seekOrdinaryInsteadOfCasualty ∧ x.anyFederalInsuranceOnThisDeposit) then v=(.outside,false)
 else if x.seekOrdinaryInsteadOfCasualty then
    v=(.ordinary (min x.totalEstimatedLossAtInstitution ((if x.marriedSeparate then 10000 else 20000)-x.expectedStateProceeds)),true)
 else v=(.subject165h x.totalEstimatedLossAtInstitution,true) := by
 simp [claimedDeposit,continues,electDeposit,hasDeposit,maximumOrdinary];grind
def failedThrift (federal : Bool) : DepositElection :=
 ⟨⟨true,true,true,true,false,false,federal,3000,25000,true,true⟩,true,true,false⟩
end TaxLaw.DamageLaw
