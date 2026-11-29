import TaxLaw.SourceReading

namespace TaxLaw.Proceeds
open SourceReading Lean

inductive Holder
  | federal | individualCA | corporateCA
  deriving DecidableEq, Repr
inductive Transferee
  | insured | partner | partnership | insuredOwnerOrOfficerOfCorporation | unrelated
  deriving DecidableEq, Repr, ToJson, FromJson

structure ValueTransfer where
  valuable : Bool
  newOwner : Transferee
  carryoverBasis : Bool
  reportablePolicySale : Bool
  pricePlusPayments : Nat
  deriving Repr, ToJson, FromJson

def restricted (h : Holder) (t : ValueTransfer) :=
  t.valuable && if h == .corporateCA then
    !(t.carryoverBasis || t.newOwner == .insuredOwnerOrOfficerOfCorporation)
  else t.reportablePolicySale || (!t.carryoverBasis && t.newOwner == .unrelated)

def purchaseLimit (h : Holder) (t : ValueTransfer) (normal : Nat) :=
  if restricted h t then t.pricePlusPayments else normal

theorem sale_overrides (t : ValueTransfer) (v : t.valuable = true) (s : t.reportablePolicySale = true) :
    restricted .federal t = true := by simp [restricted,v,s]

structure Employer where
  ownerBusinessOrRelatedIsBeneficiary : Bool
  coveredUSEmployeeAtIssue : Bool
  /-- Effective date determined after §1035 continuity, material
      changes and separation of covered lives. -/
  effectiveIssue : Date
  writtenFaceNoticeBeforeIssue : Bool
  /-- Written consent before issuance, after applying any cures allowed by guidance. -/
  priorConsentIncludingContinuedCoverage : Bool
  priorWrittenBeneficiaryNotice : Bool
  employeeWithinPrior12Months : Bool
  directorOrQualifyingHCEWhenIssued : Bool
  highUnder105hUsing35Percent : Bool
  qualifyingPaymentsOrBuyout : Nat
  premiumsPlusOtherPaidByHolder : Nat
  deriving Repr, ToJson, FromJson

def applies (h : Holder) (e : Employer) :=
  e.ownerBusinessOrRelatedIsBeneficiary && e.coveredUSEmployeeAtIssue &&
    e.effectiveIssue.stamp > (if h == .federal then 20060817 else 20100101)
def signed (e : Employer) :=
  e.writtenFaceNoticeBeforeIssue && e.priorConsentIncludingContinuedCoverage && e.priorWrittenBeneficiaryNotice
def individualException (e : Employer) :=
  e.employeeWithinPrior12Months || e.directorOrQualifyingHCEWhenIssued || e.highUnder105hUsing35Percent

def maximum (h : Holder) (e : Employer) (gross : Nat) :=
  if !applies h e || (signed e && individualException e) then gross
  else min gross (e.premiumsPlusOtherPaidByHolder + if signed e then e.qualifyingPaymentsOrBuyout else 0)

theorem needed_consent (h : Holder) (e : Employer) (v : Nat)
    (a : applies h e = true) (c : e.priorConsentIncludingContinuedCoverage = false) :
    maximum h e v = min v e.premiumsPlusOtherPaidByHolder := by simp [maximum,a,signed,c]

structure FlexibleTest where
  age : Nat
  cashValue : Nat
  netSinglePremium : Nat
  adjustedPremiums : Nat
  guidelineLimit : Nat
  amountWithoutRiders : Nat
  deriving Repr, FromJson, ToJson

def corridor (age : Nat) := max 105 (140-(age-40))
def validFlex (x : FlexibleTest) :=
  x.adjustedPremiums ≤ x.guidelineLimit && 100*x.amountWithoutRiders ≥ corridor x.age*x.cashValue

structure Death where
  verifiedContractAndCompleteHistory : Bool
  died : Date
  lifeProceeds : Nat
  interest : Nat
  transfer : ValueTransfer
  owner : Employer
  earlyFlexible : Bool
  termsLimitCash : Bool
  tests : List FlexibleTest
  statutoryFlexibleException : Bool
  deriving Repr, FromJson, ToJson

def test (x : Death) :=
  !x.earlyFlexible || x.statutoryFlexibleException ||
    (x.tests.all validFlex || (x.termsLimitCash && x.tests.all (fun t => t.cashValue ≤ t.netSinglePremium)))

def complete (x : Death) :=
  x.verifiedContractAndCompleteHistory && x.owner.effectiveIssue.valid && x.died.valid &&
    x.owner.effectiveIssue.stamp ≤ x.died.stamp && x.owner.qualifyingPaymentsOrBuyout ≤ x.lifeProceeds &&
    (!x.earlyFlexible || x.statutoryFlexibleException || !x.tests.isEmpty)

structure Amount where
  transferRestriction : Bool
  employerApplies : Bool
  employerCeiling : Nat
  excluded : Nat
  notExcluded : Nat
  interestIncome : Nat
  deriving DecidableEq, Repr, ToJson

def proceeds (h : Holder) (x : Death) : Amount :=
  let m := maximum h x.owner x.lifeProceeds
  let p := if test x then min m (purchaseLimit h x.transfer x.lifeProceeds) else 0
  ⟨restricted h x.transfer,applies h x.owner,m,p,x.lifeProceeds-p,x.interest⟩

theorem proceeds_bound (x : Death) (h : Holder) :
    let r := proceeds h x
    r.excluded + r.notExcluded = x.lifeProceeds ∧ r.excluded ≤ r.employerCeiling ∧
      r.interestIncome = x.interest := by
  have t : maximum h x.owner x.lifeProceeds ≤ x.lifeProceeds := by
    unfold maximum; split <;> omega
  simp [proceeds]; split <;> omega

structure Surrender where
  nondeathLifeAnnuityOrEndowment : Bool
  amount : Nat
  premiumsPaid : Nat
  alreadyUsed : Nat
  transfer : ValueTransfer

def recoverable (x : Surrender) :=
  min x.amount (purchaseLimit .corporateCA x.transfer x.premiumsPaid - x.alreadyUsed)

def surrender : Article "CA:24302" :=
  ⟨direct Surrender.nondeathLifeAnnuityOrEndowment recoverable⟩
def employerPolicy : Article "CA:24305" := ⟨direct complete (proceeds .corporateCA)⟩

end TaxLaw.Proceeds
