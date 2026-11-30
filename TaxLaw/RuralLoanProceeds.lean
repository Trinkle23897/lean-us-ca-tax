import TaxLaw.MedicalAndTribalAmounts
import TaxLaw.LandAndTuitionReceipts
import TaxLaw.SecuredInterest

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ProtectedLaw

structure FarmCollateral where
  loan : Lender.Loan
  leaseholdMortgageWithLien : Bool
  portion265 : Attributable265
  deriving Repr, ToJson, FromJson

def ruralRows139L (p : FarmCollateral) : List EstimateLine :=
  let l := p.loan
  let a := Lender.allocation l
  let valid := Lender.resolved l && l.issue.valid
  let q := valid && a.qualifiedPrincipal>0
  let secured := l.atAccrualSecuredInStateOrPossession && l.useAtAccrual != .other
  let lender := fun k => metTest (Lender.lender l && l.kind==k)
  let domestic := metTest l.whollyOwnedDomesticOrganizedAndPrincipalPlace
  let use := fun k => metTest (secured && l.useAtAccrual==k)
  let amount := baseLine valid a.qualifiedPrincipal
  let v := p.portion265
  let checked := v.qualifiedPortion && q
  [fractionLine valid a.excludeNumerator a.denominator ++ missingEstimate (!valid) "Mixed collateral and refinancing, principal or date.",
   metTest (Lender.lender l),lender .insuredBank,lender .regulatedInsurer,lender .domesticBankHoldingSubsidiary,
   domestic,domestic,lender .domesticInsuranceHoldingSubsidiary,lender .farmerMac,
   amount,amount,baseLine (valid && secured) (Lender.backed l),
   metTest (secured && !p.leaseholdMortgageWithLien),metTest (secured && p.leaseholdMortgageWithLien),
   metTest (!l.specifiedForeignBorrower),quarterDate (l.issue.valid && l.issue.stamp>20250704) l.issue,
   taxLine secured "Test use at accrual.",baseLine valid l.oldDebtRefinanced,metTest secured,
   use .substantiallyAgricultural,use .substantiallyFishingOrProcessing,use .aquaculture,
   metTest l.atAccrualSecuredInStateOrPossession,use .aquaculture,
   rateAtRow q 1 4,taxLine q "Treat qualified loan as wholly exempt obligation for §265.",
   fractionLine checked v.carryingInterest 4,fractionLine checked v.basis 4,
   fractionLine (checked && v.crossReferenceB6AiiConfirmed) v.debtAmount 4 ++
     missingEstimate (checked && !v.crossReferenceB6AiiConfirmed) "Resolve printed §265(b)(6)(A)(a)(ii) reference."]

def newPrincipal139L (fmv : Nat) : FarmCollateral :=
  ⟨(Lender.crop fmv 200000).loan,false,⟨true,3200,800000,800000,false⟩⟩

theorem mixed_rural_loan :
    percentage139L (newPrincipal139L 799999).loan = none ∧
    (percentage139L (newPrincipal139L 800000).loan).map (fun r => r.excludeNumerator/r.denominator) = some 4800 := by decide

end TaxLaw.IncomeDeductionsLaw
