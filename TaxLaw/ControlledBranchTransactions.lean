import TaxLaw.ForeignFunds
import TaxLaw.RevisingForeignShareBasis

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
structure SeparateInsuranceBranch where
  licensedPermanentPredominantActive : Bool
  separateAccounts : Bool
  principalPlaceInCountry : Bool
  subchapterLIfDomestic : Bool
  elected : Bool
  revocationWithConsent : Bool
  transfersIncludingCredits : Nat
  regulatoryExemptions : Nat
  deriving Repr, ToJson, FromJson
def branchSeparated (x : SeparateInsuranceBranch) :=
  x.licensedPermanentPredominantActive && x.separateAccounts && x.principalPlaceInCountry &&
  x.subchapterLIfDomestic && x.elected && !x.revocationWithConsent
structure ControlledBranchYear where
  companyEP : Overseas.ForeignEP
  duplicateRecordsAndAuthorityForSingleFiler : Bool
  branch : SeparateInsuranceBranch
  actualOrDeemedSale : Bool
  stockCost : ForeignStockBasis
  gainsOutside1248 : Nat
  maximumVoteWhenOtherCFC : Markets.Fraction
  redemption303 : Bool
  attributable1248 : Option Nat
  yearOrLonger : Bool
  soldCompanyPools : List EarningsPool
  actualConstantShare : Markets.Fraction
  hypotheticalSellingCompanyDistribution : DistributionAbroad
  cfcRecordsSeparateEPNoSpecialGainOverride : Bool
  deriving Repr, ToJson, FromJson
structure ControlledDisposition where
  branchTransfersAsDividend : Nat
  lossAdjustedBasis : Nat
  disposition : Int
  dividendOnSale : Nat
  foreignPortion : Nat
  mandatoryCFCInclusion : Nat
  shareholderInclusion : Nat
  deduction : Nat
  deriving Repr, DecidableEq, ToJson
def sellingOtherCompany (x : ControlledBranchYear) : Option ControlledDisposition := do
  let e := x.companyEP
  let b := x.branch
  let issuer := x.soldCompanyPools
  let d := x.hypotheticalSellingCompanyDistribution
  guard (x.cfcRecordsSeparateEPNoSpecialGainOverride && e.distributionBarredByForeignLaw ≤ e.earnings &&
    b.regulatoryExemptions ≤ b.transfersIncludingCredits && x.maximumVoteWhenOtherCFC.valid &&
    x.actualConstantShare.valid && issuer.all validPool && valid245A d && d.cfc)
  let branch := if branchSeparated b then b.transfersIncludingCredits-b.regulatoryExemptions else 0
  let stock ← revisedShares x.stockCost
  let gain := if x.actualOrDeemedSale then stock.dispositionGainOrLoss else 0
  guard (x.gainsOutside1248 ≤ gain.toNat)
  let sold : Markets.ForeignShares :=
    ⟨x.actualOrDeemedSale,x.maximumVoteWhenOtherCFC,x.redemption303,gain.toNat-x.gainsOutside1248,
      x.attributable1248,false,none⟩
  let dividend := if Markets.required1248 sold then Markets.dividend1248 sold else 0
  let total := totalPools issuer
  guard (dividend == 0 || total > 0)
  let foreign := DRD.ratio (total-(issuer.map (domesticEP true)).sum) total dividend
  let mandatory := if x.yearOrLonger then foreign else 0
  let share := if qualifyingOwner d then International.weight mandatory x.actualConstantShare else 0
  guard (share == d.screen.grossDividend)
  return ⟨branch,stock.basisForLossOnly,gain,dividend,foreign,mandatory,share,nominal245A d⟩
def foreignBranchRows (x : ControlledBranchYear) : List Finding :=
  let b := x.branch
  let r := sellingOtherCompany x
  let ok := r.isSome
  let n := fun f => optionalAmount (r.map f)
  [amountIf ok x.companyEP.earnings ++ reviewIf (!ok) "Check E&P basis, the two foreign-source pools and deemed distribution.",
   amountIf ok (Overseas.distributable x.companyEP),
   instructionIf ok "Maintain prescribed records as a current or former U.S. shareholder.",
   instructionIf (ok && x.duplicateRecordsAndAuthorityForSingleFiler) "Authorized common records may suffice.",
   instructionIf (ok && branchSeparated b) "Apply separate treatment for income tax and §§6038 and 6046.",
   instructionIf (ok && branchSeparated b) "Separate corporation in the branch jurisdiction.",
   n ControlledDisposition.branchTransfersAsDividend,
   instructionIf b.licensedPermanentPredominantActive "Permanent licensed insurance operations.",
   instructionIf b.separateAccounts "Separate books.",
   instructionIf b.principalPlaceInCountry "Principal place in the same country.",
   instructionIf b.subchapterLIfDomestic "Would be under subchapter L.",
   instructionIf (b.elected && !b.revocationWithConsent) "Effective election.",
   instructionIf b.elected "Continue until consent to revoke.",amountIf ok b.regulatoryExemptions,
   n ControlledDisposition.dividendOnSale,
   instructionIf (r.any (fun v => v.dividendOnSale > 0)) "Disregard the §954(c)(3)(A)(i) exception.",
   balanceIf (ok && x.actualOrDeemedSale) ((r.map (·.disposition)).getD 0),
   instructionIf (ok && x.yearOrLonger) "Post-2017 mandatory inclusion for qualifying holding period.",
   n ControlledDisposition.mandatoryCFCInclusion,n ControlledDisposition.shareholderInclusion,
   n ControlledDisposition.deduction,n ControlledDisposition.lossAdjustedBasis,n ControlledDisposition.foreignPortion]
def secondaryStockSale (year : Bool) : ControlledBranchYear :=
  let p := internationalCompany
  let source : EarningsPool := ⟨⟨2025,1,1⟩,12000,0,[],false,false,false⟩
  let dividend := {p with
    paidFrom := source,pools := [source],hybridAccountsAllocated := 0,
    screen := {p.screen with grossDividend := if year then 96 else 0}}
  ⟨⟨100000,3000,true⟩,true,⟨true,true,true,true,true,false,9000,300⟩,true,
    reducedForLossOnly 82000,0,⟨1,5⟩,false,some 800,year,p.pools,⟨1,5⟩,dividend,true⟩
set_option maxRecDepth 50000 in
theorem separate_disposition_layers :
    sellingOtherCompany (secondaryStockSale true) = some ⟨8700,75600,1000,800,480,480,96,96⟩ ∧
    sellingOtherCompany (secondaryStockSale false) = some ⟨8700,75600,1000,800,480,0,0,0⟩ :=
  by constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
