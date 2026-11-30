import TaxLaw.CompanyBusinessTests
import TaxLaw.KeyEmployeeMedicalFund

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw

structure ReservedFunds where
  benefits : ReservedBenefit
  reasonableUnpaidClaimsExcludingSub : Nat
  administrationOfThoseClaims : Nat
  levelMedicalAtCurrentCost : Nat
  levelRetireeLifeWithinCap : Nat
  highThreeDisabilityPay : Nat
  costsForSafeHarbors : DirectCosts
  noKeyEmployeeNewPlanInterim : Option Nat
  healthAssociation2791 : Bool
  currentNonretireeHealthCost : Nat
  changeToHealthClaims : Int
  requestedAssociationReserve : Nat
  deriving Repr, ToJson, FromJson

def subLimitNow (q : ReservedFunds) :=
  let c := q.costsForSafeHarbors
  q.noKeyEmployeeNewPlanInterim.getD (3*(c.subA+c.subB)/8)

def nonretireeHealthAllowance (q : ReservedFunds) :=
  if !q.healthAssociation2791 then 0 else
    min q.requestedAssociationReserve (35*((q.currentNonretireeHealthCost:Int)+q.changeToHealthClaims).toNat/100)

def lifetimeFundCost (q : ReservedFunds) :=
  if (reserveEffects q.benefits).reserve505RequirementMet then q.levelMedicalAtCurrentCost+q.levelRetireeLifeWithinCap else 0

def accountCapacity (q : ReservedFunds) :=
  q.reasonableUnpaidClaimsExcludingSub+q.administrationOfThoseClaims+lifetimeFundCost q+
    subLimitNow q+nonretireeHealthAllowance q

def ordinarySafeAccount (q : ReservedFunds) : Option Nat :=
  let c := q.costsForSafeHarbors
  if let some interim := q.noKeyEmployeeNewPlanInterim then
    if c.costsAfterExclusionsAndIndividualLimits then
      some (EmployeePlan.safeCents c.disability c.medical 0 0 (c.otherRegulatedLimits+interim))
    else none
  else safeAccount c

structure BenefitContributions where
  program : BenefitProgram
  scope : WelfareScope
  reserve : ReservedFunds
  directCostExcludingCenter : Nat
  centerInCents : Option CareCenter
  employerPaidOtherwiseDeductible : Nat
  previousExcess : Nat
  additionalToQualifiedAccounts : Nat
  qualifiedAccountValueBefore : Nat
  actuarialLimitCertified : Bool
  employeeReceipts : Nat
  otherGrossExceptEmployer : Nat
  connectedDeductions : Nat
  fundTax : Nat
  hypothetical512a3 : Nat
  attributableEmployerTax : Nat
  estimatesAmountsAndExclusionsCertifiedInCents : Bool
  deriving Repr, ToJson, FromJson

def employerDeemedInclusion (x : BenefitContributions) :=
  if x.program.vehicle == .club7Association9OrTrust17 then 0 else x.hypothetical512a3

def welfareCostFund (x : BenefitContributions) : Option EmployeePlan.Fund := do
  let k := RetirementLaw.accountLimit x.scope
  guard (x.estimatesAmountsAndExclusionsCertifiedInCents && welfareApplies x.program && k != .outsideSubpart)
  let interest := x.employeeReceipts+x.otherGrossExceptEmployer
  let attributable := if employerDeemedInclusion x > 0 then x.attributableEmployerTax else 0
  let outflow := x.connectedDeductions+x.fundTax+attributable
  guard (attributable == x.attributableEmployerTax && interest ≥ outflow)
  let center ← match x.centerInCents with | some c => (centerShare c).map (· / 60) | none => some 0
  let free := k == .noAccountCeiling
  let limit := if free then x.qualifiedAccountValueBefore+x.additionalToQualifiedAccounts else accountCapacity x.reserve
  let exempt := free || x.actuarialLimitCertified
  guard (free || (ordinarySafeAccount x.reserve).isSome)
  let safe := (ordinarySafeAccount x.reserve).getD 0
  return ⟨x.scope.employers,x.scope.highestShareBP,x.scope.individualExperienceRating,
    x.directCostExcludingCenter+center,limit,exempt,safe,x.qualifiedAccountValueBefore,x.additionalToQualifiedAccounts,
    interest-outflow,x.employerPaidOtherwiseDeductible+x.previousExcess+attributable,false,false,false,false,0,0,0,true⟩

def welfareCarry (x : BenefitContributions) :=
  (welfareCostFund x).map (fun u => u.paidPlusCarryCents-EmployeePlan.employerDeduction u)

def welfareIllustration (certified : Bool) : BenefitContributions :=
  let liability : ReservedFunds :=
    ⟨medicalForOfficer,3500000,150000,500000,350000,10000000,⟨2000000,7000000,2020,2021,0,0,0,true⟩,none,false,0,0,0⟩
  ⟨servicesPlan,⟨1,10000,false,false,false,false,100,false⟩,liability,10000000,none,
    13950000,20000,3000000,1800000,certified,20000,180000,0,0,140000,30000,true⟩
end TaxLaw.CorporateEarningsLaw
