import TaxLaw.ContractInformation
namespace TaxLaw.ProtectedLaw
open Lean
open Proceeds
-- §101(f) governs pre-1985 flexible premiums. A portion
-- giving state-law annuity benefits other than a settlement
-- option is removed from the supplied values.
structure IssueHistory where
  issued : California.Date
  insurerFixesBothAmountsAndTimes : Bool
  isExcludedAnnuityPortion : Bool
  exhaustive : Bool
  moments : List FlexibleTest
  termsEnforceNetSinglePremium : Bool
  reasonableErrorEstablished : Bool
  reasonableRemediationBeingTaken : Bool
  secretaryWaivedThisFailure : Bool
  deriving Repr,ToJson,FromJson
def flexRule (x : IssueHistory) : Option Bool :=
 if !x.issued.valid || x.issued.year≥1985 || x.insurerFixesBothAmountsAndTimes ||
    x.isExcludedAnnuityPortion || !x.exhaustive || x.moments.isEmpty then none
 else some (x.moments.all validFlex ||
      (x.termsEnforceNetSinglePremium && x.moments.all (fun y=>y.cashValue≤y.netSinglePremium)) ||
      (x.reasonableErrorEstablished && x.reasonableRemediationBeingTaken && x.secretaryWaivedThisFailure))
def RatesByAge (age : Nat) := if age≤40 then 140 else if age<75 then 180-age else 105
theorem corridor_by_age (age : Nat) : corridor age=RatesByAge age := by
 simp [corridor,RatesByAge];grind
def ProofOfContract (x : IssueHistory) : Prop :=
  (∀ y∈x.moments, y.adjustedPremiums≤y.guidelineLimit ∧
          RatesByAge y.age*y.cashValue ≤ 100*y.amountWithoutRiders) ∨
  (x.termsEnforceNetSinglePremium ∧ ∀ y∈x.moments, y.cashValue≤y.netSinglePremium) ∨
  (x.reasonableRemediationBeingTaken ∧ x.reasonableErrorEstablished ∧ x.secretaryWaivedThisFailure)
theorem both_at_all_times (x : IssueHistory) (v : Bool) :
 flexRule x=some v ↔
 x.issued.valid ∧ x.issued.year<1985 ∧ ¬x.insurerFixesBothAmountsAndTimes ∧ ¬x.isExcludedAnnuityPortion ∧
 x.exhaustive ∧ x.moments≠[] ∧ (v=true ↔ ProofOfContract x) := by
 simp [flexRule,ProofOfContract,ExclusionLaw.sameAnswer v,validFlex,corridor_by_age,and_left_comm];grind
def cannotMix : IssueHistory :=
 ⟨⟨1983,2,8⟩,false,false,true,
  [⟨41,10000,9900,20000,20000,13900⟩,⟨42,14000,15000,21000,21000,19000⟩],true,true,true,false⟩

-- Cash values are gross of surrender charges and policy loans.
-- Actuarial products and changed benefit schedules are inputs.
inductive AddOn
 | guaranteedInsurability | accident | familyTerm | premiumWaiver | other
 deriving Repr,DecidableEq,ToJson,FromJson
structure PremiumData where
 issued : California.Date
 guaranteedInterestBP : Nat
 grossCashValue : Nat
 amountPayable : Nat
 rider : AddOn
 riderAmount : Nat
 singleAtIssueAdjustedForChanges : Nat
 levelToDateAdjustedForChanges : Nat
 attainedBeginningContractYear : Nat
 deriving Repr,ToJson,FromJson
structure ApplicablePremiums where
 singleRateBP : Nat
 levelRateBP : Nat
 netSingleRateBP : Nat
 guideline : Nat
 percentage : Nat
 passesCashCorridor : Bool
 deriving DecidableEq,Repr,ToJson
def withoutAddition (x : PremiumData) :=
 if x.rider == .other then x.amountPayable else x.amountPayable-x.riderAmount
def economicTest (x : PremiumData) : Option ApplicablePremiums :=
 if !x.issued.valid || x.issued.year≥1985 || x.riderAmount>x.amountPayable then none else
 let r:=x.guaranteedInterestBP
 let n:=corridor x.attainedBeginningContractYear
 some ⟨max 600 r, max 400 r,max (if x.issued.stamp<19830701 then 300 else 400) r,
   max x.singleAtIssueAdjustedForChanges x.levelToDateAdjustedForChanges,n,
   100*(withoutAddition x)≥n*x.grossCashValue⟩
theorem rate_floors (x : PremiumData) (v : ApplicablePremiums) :
 economicTest x=some v ↔ x.issued.valid ∧ x.issued.year≤1984 ∧ x.amountPayable≥x.riderAmount ∧
  v.singleRateBP=max x.guaranteedInterestBP 600 ∧ v.levelRateBP=max x.guaranteedInterestBP 400 ∧
  v.netSingleRateBP=max x.guaranteedInterestBP (if x.issued.stamp<19830701 then 300 else 400) ∧
  v.guideline=max x.levelToDateAdjustedForChanges x.singleAtIssueAdjustedForChanges ∧
  v.percentage=RatesByAge x.attainedBeginningContractYear ∧
  (v.passesCashCorridor=true ↔ v.percentage*x.grossCashValue≤100*(withoutAddition x)) := by
 cases v;simp [economicTest,corridor_by_age,Nat.max_comm];grind
end TaxLaw.ProtectedLaw
