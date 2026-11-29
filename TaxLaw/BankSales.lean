import TaxLaw.FailedDeposits
import TaxLaw.BankReserves
namespace TaxLaw.DamageLaw
open Lean
open Financial
theorem charter_and_powers (x : Charter) (v : Bool) :
 some (institution x)=some v ↔ (v ↔ ¬x.domesticBuildingLoan →
 x.domestic ∧ x.bankOrTrustOrganizedAndOperating ∧ x.substantialDepositsLoansOrFiduciary ∧ x.supervisedAndExamined) := by
 simp [institution,ExclusionLaw.sameAnswer v];grind
structure Savings where
 mutualSavings : Bool
 sharesSubjectToAndOperatesUnderMutualLaw : Bool
 cooperativeBank : Bool
 domesticBuildingLoan : Bool
 savingsCharteredAndSupervisedAsLoanOrSimilar : Bool
 dividendsAndInterestDepositsAndWithdrawableAccountsPaidOrCredited : Nat
 withdrawableSubjectOnlyToCustomaryNotice : Bool
 deriving Repr,FromJson,ToJson
def savingsType (x : Savings) :=
 x.mutualSavings || x.sharesSubjectToAndOperatesUnderMutualLaw || x.cooperativeBank ||
 x.domesticBuildingLoan || x.savingsCharteredAndSupervisedAsLoanOrSimilar
def accounts (x : Savings) := (savingsType x,
 if savingsType x && x.withdrawableSubjectOnlyToCustomaryNotice then x.dividendsAndInterestDepositsAndWithdrawableAccountsPaidOrCredited else 0)
theorem withdrawable (x : Savings) (v : Bool × Nat) :
 some (accounts x)=some v ↔
 (v.1 ↔ x.savingsCharteredAndSupervisedAsLoanOrSimilar ∨ x.domesticBuildingLoan ∨
    x.sharesSubjectToAndOperatesUnderMutualLaw ∨ x.mutualSavings ∨ x.cooperativeBank) ∧
 (if ¬x.withdrawableSubjectOnlyToCustomaryNotice ∨ ¬v.1 then v.2=0
  else v.2=x.dividendsAndInterestDepositsAndWithdrawableAccountsPaidOrCredited) := by
 rcases v with ⟨a,b⟩;simp [accounts,savingsType];grind
structure OtherBank where
 taxpayerBank : Bool
 assetIsBankStock : Bool
 directEachClass : List (Nat × Nat)
 deriving Repr,FromJson,ToJson
def bankShares (x : OtherBank) :=
 if x.directEachClass.isEmpty || x.directEachClass.any (fun s=>s.1>s.2 || s.2==0) then none
 else some (x.taxpayerBank && x.assetIsBankStock && x.directEachClass.all BondLaw.holdsEnough)
theorem own_each_directly (x : OtherBank) (v : Bool) :
 bankShares x=some v ↔ x.directEachClass≠[] ∧ (∀ s∈x.directEachClass,s.2>0 ∧ s.1≤s.2) ∧
 (v ↔ x.assetIsBankStock ∧ x.taxpayerBank ∧ ∀ s∈x.directEachClass, 100*s.1≥80*s.2) := by
 have h (s : Nat × Nat) : BondLaw.holdsEnough s ↔ 100*s.1≥80*s.2 := by simp [BondLaw.holdsEnough];omega
 simp [bankShares];grind
structure LoanSale where
 soldDebtOrRegularOrResidualREMIC : Bool
 bank581 : Bool
 bankExceptForeignStatus : Bool
 institution591 : Bool
 smallInvestor1958 : Bool
 createdByStateActForEconomyAndIndustryRegionalOrStatewide : Bool
 primarilyForBusinessLoansNotOrdinarilyMadeExceptParticipation : Bool
 effectivelyConnectedUSBanking : Bool
 watersEdge : Bool
 deriving Repr,FromJson,ToJson
def qualifiesLender (x : LoanSale) :=
 x.bank581 || x.bankExceptForeignStatus || x.institution591 || x.smallInvestor1958 ||
 (x.createdByStateActForEconomyAndIndustryRegionalOrStatewide &&
 x.primarilyForBusinessLoansNotOrdinarilyMadeExceptParticipation)
def bankDisposition (ca : Bool) (x : LoanSale) :=
 x.soldDebtOrRegularOrResidualREMIC && qualifiesLender x &&
 (!x.bankExceptForeignStatus || x.effectivelyConnectedUSBanking || (ca && !x.watersEdge))
theorem foreign_limit (ca : Bool) (x : LoanSale) (v : Bool) :
 some (bankDisposition ca x)=some v ↔ (v ↔ qualifiesLender x ∧ x.soldDebtOrRegularOrResidualREMIC ∧
 (x.bankExceptForeignStatus → (¬ca ∨ x.watersEdge) → x.effectivelyConnectedUSBanking)) := by
 simp [bankDisposition,ExclusionLaw.sameAnswer v];grind
def overseasBank (edge : Bool) : LoanSale :=
 ⟨true,false,true,false,false,false,false,false,edge⟩
end TaxLaw.DamageLaw
