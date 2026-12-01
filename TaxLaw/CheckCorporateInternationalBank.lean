import TaxLaw.CheckCorporatePartDefinitions
import TaxLaw.LendersAndOrdinaryItems

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

/-- §23044 borrows both account definitions in 12 CFR §204.8(a).
    A counterparty can qualify under either route. -/
inductive OfficialChannel where
  | overseasOfficeOfOtherUSDepositoryOrEdgeOrAgreement
  | overseasForeignBankOffice | officeOfEstablishingEntity | otherIBF
  | foreignNationalGovernmentOrInstrumentalityPrimarilyGovernmental
  | internationalWithUSMembership | boardDesignated | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Customer where
  institution : OfficialChannel
  nonresidentOrForeignAffiliateControlledByDomesticCompanies : Bool
  fundsSolelyForOverseasOperationsOfCustomerOrItsForeignAffiliates : Bool
  deriving Repr, ToJson, FromJson

def foreignFunds (p : Customer) :=
  p.nonresidentOrForeignAffiliateControlledByDomesticCompanies &&
  p.fundsSolelyForOverseasOperationsOfCustomerOrItsForeignAffiliates

inductive BankingAccount where
  | creditByLoanOrPlacingDeposit (recipient : Customer)
  | depositPlacementOrSimilarDebt (payee : Customer)
    (documentedNeitherBearerNorNegotiable atLeastOvernight : Bool)
    (leastBusinessDaysToPaymentOrByActualWrittenNotice : Nat)
    (leastPermittedDepositCents leastPermittedNonClosingWithdrawalCents : Nat)
  | other
  deriving Repr, ToJson, FromJson

def allowedAccount : BankingAccount → Bool
  | .creditByLoanOrPlacingDeposit c => c.institution != .other || foreignFunds c
  | .depositPlacementOrSimilarDebt c documented overnight days deposit withdrawal =>
    documented && ((c.institution != .other && overnight) ||
      (foreignFunds c && days ≥ 2 && deposit ≥ 10000000 && withdrawal ≥ 10000000))
  | .other => false

def DesignatedFunds (c : Customer) :=
  c.fundsSolelyForOverseasOperationsOfCustomerOrItsForeignAffiliates ∧
  c.nonresidentOrForeignAffiliateControlledByDomesticCompanies

def UnderRegD : BankingAccount → Prop
  | .creditByLoanOrPlacingDeposit c => DesignatedFunds c ∨ c.institution ≠ .other
  | .depositPlacementOrSimilarDebt c docs stay days d w =>
    docs ∧ ((stay ∧ c.institution ≠ .other) ∨
      (days > 1 ∧ min d w ≥ 10000000 ∧ DesignatedFunds c))
  | .other => False

theorem only_ibf_deposits_or_loans (a : BankingAccount) :
    allowedAccount a ↔ UnderRegD a := by
  cases a <;> simp [allowedAccount,UnderRegD,DesignatedFunds,foreignFunds] <;> grind

structure SegregatedBooks where
  institution : Conform.Institution
  separateSetOfAssetAndLiabilityAccounts : Bool
  entries : List BankingAccount
  deriving Repr, ToJson, FromJson

def testedFacility (s : SegregatedBooks) :=
  some (ConstructionLaw.facility
     ⟨s.institution, s.separateSetOfAssetAndLiabilityAccounts, s.entries.all allowedAccount⟩)

theorem ibf_books (s : SegregatedBooks) (b : Bool) :
    testedFacility s = some b ↔
      (b = true ↔ s.separateSetOfAssetAndLiabilityAccounts ∧
       (∀ a ∈ s.entries, UnderRegD a) ∧
       s.institution ∈ [.commercial true true,.foreignUSBranchAgency,.edge,.agreement]) := by
  unfold testedFacility
  rw [ConstructionLaw.banking_abroad]
  simp only [List.all_eq_true, only_ibf_deposits_or_loans]

def ibfExample (deposit : Nat) : SegregatedBooks :=
  ⟨.edge,true,[.depositPlacementOrSimilarDebt ⟨.other,true,true⟩ true true 2 deposit 10000000]⟩

def bankFacility := scopedRule ibf_books (ibfExample 10000000)

theorem foreign_account_minimum :
    testedFacility (ibfExample 10000000) = some true ∧
    allowedAccount (.depositPlacementOrSimilarDebt ⟨.other,true,true⟩ true false 2 10000000 10000000) ∧
    ¬allowedAccount (.depositPlacementOrSimilarDebt ⟨.otherIBF,false,false⟩ true false 2 10000000 10000000) ∧
    testedFacility (ibfExample 9999999) = some false ∧
    testedFacility ⟨.edge,true,[.depositPlacementOrSimilarDebt ⟨.otherIBF,false,false⟩ true true 0 0 0]⟩ =
      some true := by decide +kernel
end TaxLaw.CheckCorporate
