import TaxLaw.VeteransMortgage
namespace TaxLaw.FinancingLaw
open Lean
-- §143(k)(11) and (13) are separate relief provisions. The
-- disaster *occurrence* date is distinct from declaration and issue.
structure RecoverHousing where
 disasterOn : Date
 declaredAt : Date
 providedAt : Date
 bondIssuedAt : Date
 assistedArea1997Act : Bool
 federallyDeclared : Bool
 electedIndividualRelief : Bool
 principalUnsafeOrDemolishedOrMovedOnOrder : Bool
 repairingOrRebuildingDamagedPrincipalHome : Bool
 cost : Nat
 deriving Repr,ToJson,FromJson
structure DisasterEffect where
 targetPriceAndIncomeWithoutFirstOwnerRule : Bool
 oneTenPercentAndNoFirstOwnerRule : Bool
 rehabAggregateLimit : Nat
 revocationRequiresConsent : Bool
 deriving DecidableEq,Repr,ToJson
def deadline (x : RecoverHousing) := ISO.afterMonths x.declaredAt 24
def recoveryDates (x : RecoverHousing) :=
 x.disasterOn.valid && x.providedAt.valid && x.declaredAt.valid && x.bondIssuedAt.valid && (deadline x).valid
def individualElection (x : RecoverHousing) :=
 x.electedIndividualRelief && x.federallyDeclared && x.disasterOn.stamp<20100101
def disasterAid (x : RecoverHousing) : Option DisasterEffect :=
 if !recoveryDates x || (x.electedIndividualRelief && !individualElection x) then none
 else some ⟨!x.electedIndividualRelief && x.assistedArea1997Act &&
              20080501<x.bondIssuedAt.stamp && x.bondIssuedAt.stamp<20100101 &&
              x.declaredAt.stamp<x.providedAt.stamp && x.providedAt.stamp≤(deadline x).stamp,
             x.electedIndividualRelief && x.principalUnsafeOrDemolishedOrMovedOnOrder &&
              x.declaredAt.stamp≤x.providedAt.stamp && x.providedAt.stamp<(deadline x).stamp,
             if x.electedIndividualRelief && x.repairingOrRebuildingDamagedPrincipalHome then min x.cost 150000 else 0,
             x.electedIndividualRelief⟩
theorem election_replaces_assisted_area (x : RecoverHousing) (v : DisasterEffect) :
 disasterAid x=some v ↔ recoveryDates x ∧
 (x.electedIndividualRelief → x.federallyDeclared ∧ x.disasterOn.stamp<20100101) ∧
 (v.targetPriceAndIncomeWithoutFirstOwnerRule ↔ ¬x.electedIndividualRelief ∧ x.assistedArea1997Act ∧
    20080502≤x.bondIssuedAt.stamp ∧ x.bondIssuedAt.stamp<20100101 ∧ x.declaredAt.stamp<x.providedAt.stamp ∧
    x.providedAt.stamp≤(deadline x).stamp) ∧
 (v.oneTenPercentAndNoFirstOwnerRule ↔ x.electedIndividualRelief ∧ x.principalUnsafeOrDemolishedOrMovedOnOrder ∧
    x.declaredAt.stamp≤x.providedAt.stamp ∧ x.providedAt.stamp<(deadline x).stamp) ∧
 (v.rehabAggregateLimit=if x.electedIndividualRelief && x.repairingOrRebuildingDamagedPrincipalHome then min 150000 x.cost else 0) ∧
 v.revocationRequiresConsent=x.electedIndividualRelief := by
 rcases v with ⟨a,b,c,d⟩; cases e:x.electedIndividualRelief <;>
 simp [disasterAid,individualElection,e,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b,Nat.min_comm] <;> grind
def recovery (elect : Bool) : RecoverHousing :=
 ⟨⟨2008,9,7⟩,⟨2008,9,10⟩,⟨2009,2,1⟩,⟨2009,1,2⟩,true,true,elect,true,true,250000⟩

structure PriorDebt where
 acquiringOrReplacingMortgage : Bool
 qualifyingConstructionOrTemporaryBridgeReplacement : Bool
 permittedReplacementForQualifiedRehabilitation : Bool
 qualifyingLandContract : Bool
 refinancingOriginalAdjustableSingleFamily : Bool
 issuerHardshipDetermination : Bool
 originalLoanYear : Nat
 bondYear : Nat
 deriving Repr,ToJson,FromJson
inductive RefinanceTest
 | prohibited | ordinary | allow12MonthsFMVNoFirstOwner
 deriving DecidableEq,Repr,ToJson
def subprime (x : PriorDebt) :=
 x.refinancingOriginalAdjustableSingleFamily && x.issuerHardshipDetermination &&
 2002≤x.originalLoanYear && x.originalLoanYear≤2007 && x.bondYear≤2010
def replaceLoan (x : PriorDebt) : RefinanceTest :=
 if subprime x then .allow12MonthsFMVNoFirstOwner
 else if !x.acquiringOrReplacingMortgage || x.qualifyingConstructionOrTemporaryBridgeReplacement ||
 x.permittedReplacementForQualifiedRehabilitation || x.qualifyingLandContract then .ordinary else .prohibited
theorem separate_2010_refinance (x : PriorDebt) (v : RefinanceTest) :
 some (replaceLoan x)=some v ↔
 (v=.allow12MonthsFMVNoFirstOwner ↔ x.refinancingOriginalAdjustableSingleFamily ∧
 x.issuerHardshipDetermination ∧ x.originalLoanYear>2001 ∧ x.originalLoanYear<2008 ∧ x.bondYear<2011) ∧
 (v=.prohibited ↔ ¬subprime x ∧ x.acquiringOrReplacingMortgage ∧
 ¬x.qualifyingConstructionOrTemporaryBridgeReplacement ∧ ¬x.permittedReplacementForQualifiedRehabilitation ∧
 ¬x.qualifyingLandContract) := by
 cases v <;> simp [replaceLoan,subprime] <;>grind
end TaxLaw.FinancingLaw
