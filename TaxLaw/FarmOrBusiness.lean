import TaxLaw.ReliefOrder
namespace TaxLaw.ExclusionLaw
open Lean
open Cancellation
def farmExclusion (ca : Bool) (x : Farm) : Option Nat :=
 if x.lastThreeGross=0 ∨ x.lastThreeGross<x.lastThreeFarm then none else some (farmRoom ca x)
def FarmLimits (ca : Bool) (x : Farm) (v : Nat) : Prop :=
 let a:=x.afterInsolvency
 let loss:=a.nol.sum+a.capital.sum+a.passiveLoss
 let credits:=a.business.sum+a.minimum+a.passiveCredit
 0<x.lastThreeGross ∧ x.lastThreeFarm≤x.lastThreeGross ∧
 (if x.qualifiedPersonDirectFarmDebt ∧ x.lastThreeGross-x.lastThreeFarm≤x.lastThreeFarm
 then v=loss+x.nextYearQualifiedBasis+(if ca then 9*credits else 3*(credits+a.foreign))
 else v=0)
theorem farm_first (ca : Bool) (x : Farm) (v : Nat) :
 farmExclusion ca x=some v ↔ FarmLimits ca x v := by
 cases ca <;> simp [farmExclusion,farmRoom,FarmLimits,farmLimit] <;> grind
-- Basis of *qualified* property (business use or held for
-- production of income) next year, after reductions for insolvency.
def cropDebt : Farm := ⟨true,70000,140000,{business:=[500]},22000⟩

inductive PropertyDebt where
 | pre1993 | acquired | constructed | reconstructed | substantiallyImproved
 | refinanced (priorQualifiedPrincipal : Nat) | none
 deriving DecidableEq, Repr, ToJson, FromJson
structure BusinessLoan where
 cCorporation : Bool
 qualifiedFarmIndebtedness : Bool
 usedInBusinessSecuredAndIncurredOrAssumedInConnection : Bool
 federalElection : Bool
 kind : PropertyDebt
 principalImmediatelyBefore : Nat
 marketValueImmediatelyBefore : Nat
 otherQualifiedPrincipalSecuredOnIt : Nat
 eligibleDepreciableRealBasisAfterOthersExcludingContemplation : Nat
 qualifiedRemainderAfterBankruptcyOrInsolvency : Nat
 deriving Repr, ToJson, FromJson

def financed (x : BusinessLoan) := match x.kind with
 | .none => 0
 | .refinanced n => min x.principalImmediatelyBefore n
 | _ => x.principalImmediatelyBefore
def businessTerms (x : BusinessLoan) : RealBusiness :=
 ⟨x.usedInBusinessSecuredAndIncurredOrAssumedInConnection,!x.qualifiedFarmIndebtedness,
   x.federalElection, financed x, x.otherQualifiedPrincipalSecuredOnIt, x.marketValueImmediatelyBefore,
   x.eligibleDepreciableRealBasisAfterOthersExcludingContemplation⟩
def permittedReduction (x : BusinessLoan) :=
 min x.qualifiedRemainderAfterBankruptcyOrInsolvency (businessLimit (businessTerms x) x.cCorporation)

def room (x : BusinessLoan) :=
 financed x + x.otherQualifiedPrincipalSecuredOnIt -
    max x.marketValueImmediatelyBefore x.otherQualifiedPrincipalSecuredOnIt

def RealLimits (x : BusinessLoan) (v : Nat) : Prop :=
 if x.usedInBusinessSecuredAndIncurredOrAssumedInConnection ∧ x.federalElection ∧
   x.cCorporation=false ∧ x.qualifiedFarmIndebtedness=false
 then v=min (min (room x) x.eligibleDepreciableRealBasisAfterOthersExcludingContemplation)
       x.qualifiedRemainderAfterBankruptcyOrInsolvency
 else v=0
theorem reduce_depreciable (x : BusinessLoan) (v : Nat) :
 some (permittedReduction x)=some v ↔ RealLimits x v := by
 have cap : room x=financed x-(x.marketValueImmediatelyBefore-x.otherQualifiedPrincipalSecuredOnIt) := by
    unfold room;omega
 simp [permittedReduction,businessTerms,RealLimits,cap,businessLimit];grind

def professionalDebt : BusinessLoan :=
 ⟨false,false,true,true,.refinanced 73000,80000,65000,3000,46000,30000⟩

-- Whether a new election is properly made or an existing one
-- remains in force. CA follows a federal §108(c) choice.
structure Choice108 where
 electionAlreadyMade : Bool
 requestToRevoke : Bool
 secretaryConsents : Bool
 newElectionMadeInRegulatoryManner : Bool
 onDischargeYearReturnOrOtherPermittedTime : Bool
 deriving Repr, FromJson, ToJson

def chosen108 (x : Choice108) :=
 if x.electionAlreadyMade then !(x.requestToRevoke && x.secretaryConsents)
 else x.newElectionMadeInRegulatoryManner && x.onDischargeYearReturnOrOtherPermittedTime
theorem consent_only (x : Choice108) (v : Bool) :
 some (chosen108 x)=some v ↔ (v=true ↔
 (x.electionAlreadyMade ∧ (x.requestToRevoke → ¬x.secretaryConsents)) ∨
 (¬x.electionAlreadyMade ∧ x.newElectionMadeInRegulatoryManner ∧ x.onDischargeYearReturnOrOtherPermittedTime)) := by
 cases h : x.electionAlreadyMade <;> simp [chosen108,h] <;> grind
def stateChoice (fedAndAttemptedSeparateCaliforniaElection : Bool × Bool) :=
 (fedAndAttemptedSeparateCaliforniaElection.1,false)
theorem binding_choice (x : Bool × Bool) (v : Bool × Bool) :
 some (stateChoice x)=some v ↔ (v.1=true ↔ x.1) ∧ v.2=false := by
 cases v;simp [stateChoice];grind
end TaxLaw.ExclusionLaw
