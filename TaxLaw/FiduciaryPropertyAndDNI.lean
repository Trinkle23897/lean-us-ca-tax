import TaxLaw.TrustAllowances

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open TrustIncome

structure DistributionAsset where
  trustBasis : Nat
  fmv : Nat
  gainOrLossOtherwiseRecognized : Int := 0
  excluded663a : Bool := false
  deriving Repr, ToJson, FromJson

namespace DistributionAsset
def realized (x : DistributionAsset) (election : Bool) : Int :=
  if election && !x.excluded663a then (x.fmv : Int)-x.trustBasis else x.gainOrLossOtherwiseRecognized
def newBasis (x : DistributionAsset) (election : Bool) :=
  ((x.trustBasis : Int)+x.realized election).toNat
def carried (x : DistributionAsset) (election : Bool) :=
  if x.excluded663a then 0 else min x.fmv (x.newBasis election)
end DistributionAsset

structure DistributionShare where
  requiredIncome : Nat
  otherCashEligible : Nat := 0
  assets : List DistributionAsset := []
  beneficiaryEstimatedTax : Nat := 0
  beneficiaryBackupWithholding : Nat := 0
  applicableBeneficiaryYear : Nat := 2025
  deriving Repr, ToJson, FromJson

structure EstateLedger where
  trust : Estate642
  -- Tax items after property realizations and loss restrictions, excluding
  -- §641(c) items and before the deductions separately specified here.
  netBefore642AndDistribution : Int
  preferentialAfterAllocation : Nat := 0
  capitalGainRetainedInPrincipal : Nat := 0
  deductedCapitalLossExcludedForDNI : Nat := 0
  extraordinaryDividendsToPrincipal : Nat := 0
  exemptInterestAfterExpensesAndCharitableShare : Nat := 0
  otherDNIModifications : Int := 0
  foreign : Bool := false
  foreignExcludedIncomeNetOfExpenseAndCharitableShare : Int := 0
  usTreatyAdjustment : Int := 0
  foreignCapitalNetBeyondTaxable : Int := 0
  accountingIncome : Nat := 0
  corpusDistributed : Bool := false
  charityTerms : Bool := false
  regularShares : List DistributionShare
  selected : Nat := 0
  recognitionElected643e : Bool := false
  revokedWithConsent : Bool := false
  commonGrantorsAndBeneficiaries : Bool := false
  avoidancePrincipalPurpose : Bool := false
  estimatesElectionDay : Option Nat := none
  foreignIntermediaryNotGrantor : Nat := 0
  usOwnerOrBeneficiary : Bool := false
  relatedUSUser : Bool := false
  userTaxExempt : Bool := false
  relatedToMultiple : Bool := false
  loanOrUseSubjectToRegulations : Bool := false
  cashOrSecuritiesLoan : Nat := 0
  useFMV : Nat := 0
  promptlyPaidForUse : Nat := 0
  deriving Repr, ToJson, FromJson

namespace EstateLedger
def elect (x : EstateLedger) := x.recognitionElected643e && !x.revokedWithConsent
def estimates (x : EstateLedger) :=
  (!x.trust.estate || x.trust.finalYear) && x.estimatesElectionDay.any (· ≤ 65)
def credit (x : EstateLedger) (b : DistributionShare) :=
  if x.estimates then b.beneficiaryEstimatedTax else 0
def borrow (x : EstateLedger) :=
  if x.foreign && !x.userTaxExempt && x.loanOrUseSubjectToRegulations && (x.usOwnerOrBeneficiary || x.relatedUSUser)
  then x.cashOrSecuritiesLoan+(x.useFMV-x.promptlyPaidForUse) else 0
def distribute (x : EstateLedger) (b : DistributionShare) :=
  b.otherCashEligible+x.credit b+(b.assets.map fun a => a.carried x.elect).sum
def current (x : EstateLedger) := (x.regularShares.map (·.requiredIncome)).sum
def later (x : EstateLedger) := (x.regularShares.map x.distribute).sum+x.borrow+x.foreignIntermediaryNotGrantor
def ordinaryTrust (x : EstateLedger) :=
  let charitable := x.charityTerms || x.trust.charitableExpense>0
  simple ⟨x.trust.kind,charitable,x.corpusDistributed,x.current,x.later,0,0⟩
def net (x : EstateLedger) : Int :=
  let a := x.trust
  x.netBefore642AndDistribution-a.waiver-a.amortization-a.netOperatingLossDeduction-
    a.depreciationDepletionNetOfBeneficiaries-a.charitableExpense
def modified (x : EstateLedger) : TrustIncome.DNI :=
  ⟨x.net,if x.foreign then 0 else x.capitalGainRetainedInPrincipal,
   if x.foreign then 0 else x.deductedCapitalLossExcludedForDNI,
   if x.ordinaryTrust then x.extraordinaryDividendsToPrincipal else 0,
   x.exemptInterestAfterExpensesAndCharitableShare,
   x.otherDNIModifications+(if x.foreign then x.foreignExcludedIncomeNetOfExpenseAndCharitableShare+
      x.usTreatyAdjustment+x.foreignCapitalNetBeyondTaxable else 0)⟩
def dni (x : EstateLedger) := disposable x.modified
def book (x : EstateLedger) : Distribution :=
  ⟨x.trust.kind,x.charityTerms || x.trust.charitableExpense>0,x.corpusDistributed,x.current,
    x.later,x.dni,min x.dni x.exemptInterestAfterExpensesAndCharitableShare⟩
def selectedShare (x : EstateLedger) := x.regularShares[x.selected]?

def rows643 (x : EstateLedger) : List EstimateLine :=
  let ok := separate x.trust.kind
  let t := metTest
  let f := ok && x.foreign
  let i := x.modified
  let b := x.selectedShare
  let wh := b.map (·.beneficiaryBackupWithholding)
  let assets := x.regularShares.flatMap (·.assets)
  let subject := assets.filter (!·.excluded663a)
  let noncash := ok && !subject.isEmpty
  let basis := (subject.map fun a => a.newBasis x.elect).sum
  let amt := (subject.map fun a => a.carried x.elect).sum
  let change := (subject.map fun a => a.realized x.elect).sum
  let vote := noncash && x.elect
  let no := noncash && !x.elect
  let annual := ok && x.estimates
  let tax := baseLine annual ((b.map x.credit).getD 0)
  let endYear := x.trust.finalYear && x.trust.estate
  let special := ok && x.borrow>0
  [baseLine ok x.dni,baseLine ok 0,baseLine ok 0,
   baseLine (ok && !f) i.allocatedCapitalGainRetained ++ baseLine (ok && !f) i.excludedNetCapitalLoss,
   baseLine x.ordinaryTrust i.extraordinaryRetainedExcludable,baseLine ok i.interestExemptNet,t f,
   signedLine f x.foreignExcludedIncomeNetOfExpenseAndCharitableShare,signedLine f x.usTreatyAdjustment,
   signedLine f x.foreignCapitalNetBeyondTaxable,t f,baseLine ok x.trust.charitableExpense,
   baseLine ok x.accountingIncome,t b.isSome,t wh.isSome,knownDollars wh,knownDollars wh,
   baseLine ok (x.regularShares.map (·.beneficiaryBackupWithholding)).sum,
   baseLine noncash basis,baseLine noncash (subject.map (·.trustBasis)).sum,signedLine noncash change,
   baseLine no amt,baseLine no basis,baseLine no (subject.map (·.fmv)).sum,
   t vote,t vote,signedLine vote change,baseLine vote amt,
   numbers vote subject.length,t x.revokedWithConsent,t (assets.any (·.excluded663a)),
   taxLine (x.commonGrantorsAndBeneficiaries && x.avoidancePrincipalPurpose) "Aggregate these trusts.",
   t x.commonGrantorsAndBeneficiaries,t x.avoidancePrincipalPurpose,taxLine ok "Count spouses together.",
   t annual,tax,tax,t annual,tax,quarterDate annual ⟨x.trust.year+1,1,15⟩,
   numbers annual (x.estimatesElectionDay.getD 0),t endYear,t endYear,t endYear,
   baseLine (ok && x.foreignIntermediaryNotGrantor>0) x.foreignIntermediaryNotGrantor,
   t special,t special,t (special && x.usOwnerOrBeneficiary),
   t (special && !x.usOwnerOrBeneficiary && x.relatedUSUser),baseLine special x.borrow,t special,
   baseLine special x.cashOrSecuritiesLoan,t x.relatedUSUser,
   missingEstimate (special && x.relatedToMultiple) "Allocate to related beneficiaries under regulations.",
   t x.userTaxExempt,taxLine special "Exclude from §651.",baseLine f (min x.useFMV x.promptlyPaidForUse),
   taxLine special "Disregard later principal transactions and return of the property."]
end EstateLedger

theorem one_asset_election (p : DistributionAsset) (h : p.excluded663a=false) :
    p.newBasis true=p.fmv ∧ p.carried true=p.fmv := by
  simp [DistributionAsset.newBasis,DistributionAsset.realized,DistributionAsset.carried,h]
  omega

end TaxLaw.IncomeDeductionsLaw
