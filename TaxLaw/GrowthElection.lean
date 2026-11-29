import TaxLaw.SecuredInterest
import TaxLaw.FutureAccounts
namespace TaxLaw.ProtectedLaw
open Lean
-- The election attached to a return and the year to which
-- funding applies are separate. All dates here are calendar dates.
structure GrowthIRA where
 year : Nat
 ageYearEnd : Nat
 exclusiveHolderOrBeneficiariesIRA408a : Bool
 createdBySecretary : Bool
 ssn24h7BeforeElection : Bool
 secretaryElectionOnSufficientInformationNoPriorPrivate : Bool
 prescribedPrivateElectionNoPriorSecretary : Bool
 usOrganizedFundedByQualifiedFullRollover : Bool
 designatedAsPrescribedAtCreation : Bool
 instrumentEnforcesContributionDistributionInvestmentRules : Bool
 deriving Repr,ToJson,FromJson
def validOpening (x : GrowthIRA) :=
 x.year≥2026 && x.ageYearEnd<18 && x.exclusiveHolderOrBeneficiariesIRA408a &&
 x.designatedAsPrescribedAtCreation && x.instrumentEnforcesContributionDistributionInvestmentRules &&
 ((x.createdBySecretary && x.ssn24h7BeforeElection &&
   (x.secretaryElectionOnSufficientInformationNoPriorPrivate || x.prescribedPrivateElectionNoPriorSecretary)) ||
     x.usOrganizedFundedByQualifiedFullRollover)
theorem new_or_rolled (x : GrowthIRA) (v : Bool) :
 some (validOpening x)=some v ↔ (v ↔ x.year>2025 ∧ x.ageYearEnd≤17 ∧
 x.exclusiveHolderOrBeneficiariesIRA408a ∧ x.designatedAsPrescribedAtCreation ∧
 x.instrumentEnforcesContributionDistributionInvestmentRules ∧
 (x.usOrganizedFundedByQualifiedFullRollover ∨ (x.createdBySecretary ∧ x.ssn24h7BeforeElection ∧
   (x.prescribedPrivateElectionNoPriorSecretary ∨ x.secretaryElectionOnSufficientInformationNoPriorPrivate)))) := by
 simp [validOpening,ExclusionLaw.sameAnswer v];grind

structure ChildElection where
 taxYear : Nat
 dateBorn : Date
 citizenQualifyingChild152c : Bool
 anyPrior6434Election : Bool
 prescribedAndSSN24h7Included : Bool
 ssnIssued : Date
 election : Date
 underPossessionMirrorCode : Bool
 deriving Repr,ToJson,FromJson
structure Pilot where
 childsPaymentProtectedFromListedOffsets : Nat
 firstPossibleAccountDepositStamp : Nat
 overpaymentInterestNotBeforeStamp : Nat
 deriving Repr,ToJson,DecidableEq
def pilot (x : ChildElection) : Option Pilot :=
 if x.taxYear≥2026 && x.dateBorn.valid && x.election.valid && x.ssnIssued.valid &&
   2025≤x.dateBorn.year && x.dateBorn.year≤2028 && x.dateBorn.stamp≤x.ssnIssued.stamp &&
   x.citizenQualifyingChild152c && !x.anyPrior6434Election && x.prescribedAndSSN24h7Included &&
   x.ssnIssued.stamp<x.election.stamp && !x.underPossessionMirrorCode
 then some ⟨1000,max x.election.stamp 20260704,20280101⟩ else none
theorem once_to_child (x : ChildElection) (v : Pilot) :
 pilot x=some v ↔
 x.taxYear>2025 ∧ ¬x.underPossessionMirrorCode ∧ x.citizenQualifyingChild152c ∧ ¬x.anyPrior6434Election ∧
 x.prescribedAndSSN24h7Included ∧ x.dateBorn.valid ∧ x.ssnIssued.valid ∧ x.election.valid ∧
 2024<x.dateBorn.year ∧ x.dateBorn.year<2029 ∧ x.dateBorn.stamp≤x.ssnIssued.stamp ∧
 x.ssnIssued.stamp<x.election.stamp ∧ v=⟨1000,max 20260704 x.election.stamp,20280101⟩ := by
 simp [pilot];grind
def filingDay (issuedDay : Nat) : ChildElection :=
 ⟨2026,⟨2025,1,1⟩,true,false,true,⟨2026,4,issuedDay⟩,⟨2026,4,15⟩,false⟩

structure Investment530 where
 mutualOrExchangeTraded : Bool
 tracksIndex : Bool
 standardPoor500 : Bool
 primarilyUSEquities : Bool
 regulatedFuturesTradedOnQualifiedBoard : Bool
 industryOrSectorIndex : Bool
 leveraged : Bool
 expensesPerMillion : Nat
 meetsSecretarysOtherCriteria : Bool
 deriving Repr,ToJson,FromJson
def eligibleIndex (x : Investment530) :=
 x.mutualOrExchangeTraded && x.tracksIndex && !x.industryOrSectorIndex &&
 (x.standardPoor500 || (x.primarilyUSEquities && x.regulatedFuturesTradedOnQualifiedBoard)) &&
 !x.leveraged && x.expensesPerMillion≤1000 && x.meetsSecretarysOtherCriteria
theorem tracking_and_cost (x : Investment530) (v : Bool) :
 some (eligibleIndex x)=some v ↔ (v ↔ x.mutualOrExchangeTraded ∧ x.tracksIndex ∧
 ¬x.leveraged ∧ x.meetsSecretarysOtherCriteria ∧ 1000*x.expensesPerMillion≤1000000 ∧
 ¬x.industryOrSectorIndex ∧
 (x.standardPoor500 ∨ (x.primarilyUSEquities ∧ x.regulatedFuturesTradedOnQualifiedBoard))) := by
 simp [eligibleIndex,ExclusionLaw.sameAnswer v];grind
end TaxLaw.ProtectedLaw
