import TaxLaw.ForeignInsurers
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open California (Date)

structure ContiguousCompany where
  domesticLife : Bool
  isMutual : Bool
  coversLivesOrHealthInContiguousCountry : Bool
  principalBranchThere : Bool
  qualifiesIfDomesticSeparate : Bool
  timelyElectionOrContinuing : Bool
  consentedRevocation : Bool
  firstYear : Bool
  separateAccountsRegularOrPrescribed : Option Bool
  branchIncome : Int
  branchAssetFMV : Nat
  adjustedBasis : Nat
  reimbursed : Nat
  transferredOrCredited : Nat
  cumulativeTentativeDecrease : Nat
  previouslyAdded : Nat
  allocableForeignIncomeTaxes : Nat
  includesPre1984 : Bool
  transferToLocalCorporationOfSimilarContracts : Bool
  transferredFMV : Nat
  deriving Repr, ToJson, FromJson

def branchAccount (x : ContiguousCompany) : Insurers.BorderBranch :=
  ⟨x.domesticLife && x.isMutual,x.coversLivesOrHealthInContiguousCountry,x.principalBranchThere,
    x.qualifiesIfDomesticSeparate,x.timelyElectionOrContinuing,x.consentedRevocation,x.firstYear,
    x.branchAssetFMV,x.adjustedBasis,x.transferredOrCredited,x.cumulativeTentativeDecrease,
    x.previouslyAdded,x.allocableForeignIncomeTaxes⟩
def stockBranch814 (x : ContiguousCompany) :=
  !x.isMutual && x.domesticLife && x.coversLivesOrHealthInContiguousCountry &&
    x.principalBranchThere && x.qualifiesIfDomesticSeparate && x.timelyElectionOrContinuing &&
    !x.consentedRevocation && x.transferToLocalCorporationOfSimilarContracts
def gainOnStockTransfer (x : ContiguousCompany) :=
  let gains := Insurers.saleGain (branchAccount x)
  (100 * gains * x.transferredFMV + x.branchAssetFMV/2) / x.branchAssetFMV

def adjoiningBranchRows (x : ContiguousCompany) : List Finding :=
  let b := branchAccount x
  let elected := Insurers.electedBranch b
  let stock := stockBranch814 x
  let valid := x.separateAccountsRegularOrPrescribed.isSome && x.transferredFMV ≤ x.branchAssetFMV &&
    (!x.firstYear || x.previouslyAdded == 0)
  let branch := valid && elected
  let any := valid && (elected || stock)
  let say := instructionIf branch
  [say "Domestic mutual company." ++
     reviewIf ((elected || stock) && !valid) "Reconcile the separate branch ledger and transferred assets.",
   say "Life insurer.",say "Eligible contiguous country branch.",say "Election in effect.",
   balanceIf branch x.branchIncome ++ say "Exclude the separately accounted items.",
   say "Qualifying branch.",say "Life or health risks of contiguous-country residents.",
   say "Principal place of business there.",say "A mutual life insurer if separate and domestic.",
   say "Include related contracts, reinsurance, health, accident, life and annuities.",
   say "Separately account for income, exclusions, deductions, assets, reserves, liabilities and surplus.",
   instructionIf (branch && x.separateAccountsRegularOrPrescribed == some true) "Use a clearly reflecting regular method.",
   instructionIf (branch && x.separateAccountsRegularOrPrescribed == some false) "Use the prescribed method.",
   amountIf (branch && x.firstYear) (Insurers.saleGain b),
   amountIf branch x.reimbursed ++ say "Account for cost reimbursement as from a separate person.",
   amountIf any (Insurers.branchTransfer b),amountIf any (x.cumulativeTentativeDecrease-x.previouslyAdded),
   amountIf any x.cumulativeTentativeDecrease,amountIf any x.previouslyAdded,
   instructionIf (any && x.includesPre1984) "For pre-1984 years use LICTI without this transfer provision.",
   amountIf branch x.allocableForeignIncomeTaxes ++ say "No deduction or credit for foreign taxes on excluded income.",
   say "Treat as a foreign corporation for §§881, 882 and 1442, applying the relevant treaty.",
   say "Elect by the extended due date for the country. Continue until revocation by consent.",
   centsIf (valid && stock) (gainOnStockTransfer x) ++
     instructionIf (valid && stock) "§367 does not apply. Exclude the local company stock and apply the transfer cap. Limit deemed gain to the share of first-day asset value transferred."]

def adjoiningCompany (isMutual : Bool) : ContiguousCompany :=
  ⟨true,isMutual,true,true,true,true,false,true,some true,125000,900000,630000,7000,200000,125000,
   0,15000,false,true,300000⟩
def continuingBranch := {adjoiningCompany true with
  firstYear := false,cumulativeTentativeDecrease := 310000,previouslyAdded := 212000}
theorem partial_stock_branch_transfer :
    Insurers.saleGain (branchAccount (adjoiningCompany true)) = 270000 ∧
    Insurers.branchTransfer (branchAccount continuingBranch) = 98000 ∧
    gainOnStockTransfer (adjoiningCompany false) = 9000000 := by decide +kernel

structure CarrierCreditCap where
  domestic801or831 : Bool
  life : Bool
  income801bOr832a : Nat
  taxesAvailableBefore814 : Nat
  taxesExcluded814 : Nat
  limit904AfterAllAdjustments : Nat
  deriving Repr, ToJson, FromJson
def insurerCreditRows (x : CarrierCreditCap) : List Finding :=
  let c := Insurers.companyCredit (if x.life then .life else .otherInsurance)
    (x.taxesAvailableBefore814-x.taxesExcluded814) x.limit904AfterAllAdjustments
  [amountIf (x.domestic801or831 && x.taxesExcluded814 ≤ x.taxesAvailableBefore814) ((c.map Prod.snd).getD 0) ++
     instructionIf (!x.domestic801or831) "For foreign carriers use the prescribed income definition in applying §906.",
   amountIf x.life x.income801bOr832a,amountIf (!x.life) x.income801bOr832a]

def insurerPeriodRows (x : Option Date) : List Finding :=
  [optionalDate (x.filter (·.valid)) ++
    instructionIf (x.any (·.valid)) "A consolidated filer may adopt this parent's year under regulations." ++
    instructionIf x.isNone "Use a calendar year." ++ reviewIf (x.any (fun d => !d.valid)) "Check the parent year-end."]

def conditions845 (x : Bool × Bool × Bool) : List Finding :=
  let (related,necessity,avoidance) := x
  let proper := instructionIf (related && necessity)
  [instructionIf related "§482 related parties, effective agency or conduit reinsurance.",
   proper "Secretary may allocate agreement items.",proper "Secretary may recharacterize the items.",
   proper "Secretary may make other adjustments.",
   proper "Necessity finding for proper amount, source or character.",
   instructionIf (avoidance && Insurers.secretaryMayAdjust related necessity avoidance)
     "Adjust for significant avoidance, including termination each December 31 and reinstatement January 1."]
end TaxLaw.CorporateEarningsLaw
