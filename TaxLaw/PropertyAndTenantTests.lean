import TaxLaw.RealtyTrustClassification

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EntityIncomeLaw

/-- One property and one lease including any embedded impermissible services.
    Ratios and ownership are after attribution. Profit-dependent and
    controlled-increase deductions must be distinct from each other and
    from the nonqualifying personal-property component. -/
structure LeasedRealty where
  service : TenantService
  pairedRent : Nat
  qualifyingServiceCharges : Nat := 0
  beginningTotal : Nat
  endingTotal : Nat
  beginningPersonal : Nat := 0
  endingPersonal : Nat := 0
  profitDependentOutsideException : Nat := 0
  tenantVoteOrAssetsBP : Nat := 0
  tenantValueOrProfitsBP : Nat := 0
  contractorOwnsREITBP : Nat := 0
  owners35AtTrustOwnContractorBP : Nat := 0
  servicesProvidedByTRS : Bool := false
  tenantTRS : Bool := false
  unrelatedSpaceBP : Nat := 0
  spacePreviouslyMetNoIncrease : Bool := false
  spaceIncreasedTimelyRestored : Bool := false
  rentComparableEachRequiredDate : Bool := false
  increaseFromModification : Nat := 0
  hotelMotel : Bool := false
  transientUnitsBP : Nat := 0
  authorizedWageringBusiness : Bool := false
  qualifiedHealthCare : Bool := false
  operatedByThisContractor : Bool := false
  contractorInSameBusinessForUnrelatedAtAgreement : Bool := false
  deriving Repr, ToJson, FromJson

def independentOperator (x : LeasedRealty) : Bool :=
  max x.contractorOwnsREITBP x.owners35AtTrustOwnContractorBP <= 3500

def rentServicer (x : LeasedRealty) :=
  x.servicesProvidedByTRS || (independentOperator x && x.service.independentContractorWithNoIncomeToTrustOrTaxableSubsidiary)

def tenantServiceAmount (ca : Bool) (x : LeasedRealty) :=
  disallowedRents ca {x.service with independentContractorWithNoIncomeToTrustOrTaxableSubsidiary := rentServicer x}

def comparableSpace (x : LeasedRealty) :=
  x.tenantTRS && x.rentComparableEachRequiredDate &&
    (x.unrelatedSpaceBP >= 9000 || x.spacePreviouslyMetNoIncrease || x.spaceIncreasedTimelyRestored)

def qualifiedLodging (x : LeasedRealty) :=
  !x.authorizedWageringBusiness && (x.hotelMotel || x.transientUnitsBP > 5000)

def eligibleFacility (x : LeasedRealty) :=
  x.tenantTRS && (x.qualifiedHealthCare || qualifiedLodging x) && x.operatedByThisContractor &&
    independentOperator x && x.contractorInSameBusinessForUnrelatedAtAgreement

def tangibleLeaseExcess (x : LeasedRealty) :=
  let personal := x.beginningPersonal + x.endingPersonal
  let value := x.beginningTotal + x.endingTotal
  if mixedAssetTest personal value then 0 else DRD.ratio personal value x.pairedRent

/-- Twice the eligible dollars. Keep half-dollar precision for service cost
    floors. Applies only to the identified property and related services. -/
def qualifyingRentTwice (ca : Bool) (x : LeasedRealty) : Option Nat := do
  let property := x.service.allPropertyAmountsForPercentage
  guard (x.beginningTotal+x.endingTotal > 0 && x.beginningPersonal <= x.beginningTotal &&
    x.endingPersonal <= x.endingTotal && x.pairedRent+x.qualifyingServiceCharges == property)
  let affected ← tenantServiceAmount ca x
  let ownership := max x.tenantVoteOrAssetsBP x.tenantValueOrProfitsBP
  if affected == 2*property || (ownership >= 1000 && !comparableSpace x && !eligibleFacility x) then return 0
  let increase := if comparableSpace x && !eligibleFacility x && ownership > 5000 then x.increaseFromModification else 0
  let removed := 2*(tangibleLeaseExcess x+x.profitDependentOutsideException+increase)+affected
  guard (removed <= 2*property)
  return 2*property-removed

def rentsOfREIT (x : LeasedRealty) : List Finding :=
  let rule := instructionIf true
  let sum := x.beginningTotal + x.endingTotal
  let personal := x.beginningPersonal + x.endingPersonal
  let excludedPersonal := tangibleLeaseExcess x
  let ownership := max x.tenantVoteOrAssetsBP x.tenantValueOrProfitsBP
  let related := ownership >= 1000
  let controlled := ownership > 5000
  let contractor := independentOperator x
  let space := comparableSpace x
  let facility := eligibleFacility x
  let service := tenantServiceAmount false x
  let disallowed := service.getD 0
  let allowed := qualifyingRentTwice false x
  [optionalAmount (allowed.map (fun v => (v+1)/2)) ++ reviewIf allowed.isNone "Check distinct nonqualifying components, values and service denominator.",
   amountIf true x.pairedRent,
   amountIf true x.qualifyingServiceCharges,
   amountIf true excludedPersonal ++ instructionIf (excludedPersonal > 0) "Exclude full personal portion above fifteen percent.",
   ratioIf (sum > 0) personal sum,
   rule "Rent exclusions.",
   amountIf true x.profitDependentOutsideException ++ instructionIf true "Ignore fixed percentages of receipts or sales.",
   instructionIf related "Related tenant subject to taxable subsidiary exceptions.",
   ratioIf true x.tenantVoteOrAssetsBP 10000,
   ratioIf true x.tenantValueOrProfitsBP 10000,
   shareIf service.isSome disallowed 2,
   instructionIf contractor "Independent under both ownership limits.",
   ratioIf true x.contractorOwnsREITBP 10000,
   ratioIf true x.owners35AtTrustOwnContractorBP 10000,
   rule "For listed classes count only greater-than-five-percent holders in ownership numerator.",
   rule "Exclude only prescribed proportion for profit-dependent subleases.",
   rule "Attribute under modified §318.",
   rule "Substitute ten percent in corporate attribution.",
   rule "For downward partnership attribution count only partners with at least twenty-five percent of profits or capital.",
   rule "Qualified rent exception.",
   rule "Tenant derives substantially all income from subleasing substantially all property.",
   rule "Subleases earn qualifying rents.",
   rule "Restore attributable qualified rents.",
   rule "Test as if trust received rents.",
   rule "Impermissible tenant services.",
   rule "Include direct or indirect charges.",
   rule "Services to tenants.",
   rule "Management or operation.",
   shareIf service.isSome disallowed 2 ++ instructionIf (service.isSome && disallowed > 0 && disallowed == 2*x.service.allPropertyAmountsForPercentage) "Disqualify property receipts when impermissible services exceed one percent.",
   rule "Service exceptions.",
   instructionIf (rentServicer x) "Uncompensated-to-REIT independent contractor or taxable subsidiary.",
   instructionIf x.service.wouldBeExcludedUnder512b3In511a2 "Otherwise within §512(b)(3) exclusion.",
   shareIf true (serviceFloor x.service) 2,
   rule "Count impermissible service amounts as gross income under both tests.",
   instructionIf x.tenantTRS "Consider taxable subsidiary exceptions.",
   ratioIf true x.unrelatedSpaceBP 10000,
   instructionIf space "Apply comparability for space.",
   rule "Check market rents.",
   rule "At entry.",
   rule "At each extension.",
   rule "At each effective increase through modification.",
   amountIf (related && space && controlled && !facility) x.increaseFromModification,
   rule "Controlled taxable subsidiary.",
   rule "More than half votes.",
   rule "More than half value.",
   instructionIf x.spacePreviouslyMetNoIncrease "Continue space test without increase.",
   instructionIf x.spaceIncreasedTimelyRestored "Space requalified by succeeding calendar quarter close.",
   instructionIf facility "Qualified lodging or health care property operated by eligible independent contractor.",
   rule "TRS license alone permitted.",
   rule "Outside U.S. supervised TRS employees permitted.",
   rule "Eligible operator requirements.",
   instructionIf (contractor && x.contractorInSameBusinessForUnrelatedAtAgreement) "Independently operating same property type for unrelated person when agreement made.",
   rule "Specified arrangements permitted.",
   rule "TRS bears operating costs.",
   rule "TRS receives revenues net of expenses and operator fee.",
   rule "REIT landlord income from other property under qualifying legacy lease.",
   rule "Apply later of January 1, 1999",
   rule "and first qualifying contract with operator.",
   rule "Continuing leases.",
   rule "Renewal on existing terms.",
   rule "Replacement lease.",
   rule "Existing lease at relevant date.",
   rule "Similar or lesser benefit.",
   rule "Definitions.",
   instructionIf (qualifiedLodging x) "No legally licensed wagering business at lodging facility.",
   rule "Lodging.",
   rule "Hotel.",
   rule "Motel.",
   ratioIf true x.transientUnitsBP 10000,
   rule "Include customary related amenities of comparable unrelated property.",
   rule "Operating includes managing.",
   rule "Related parties under common employer rules of §52(a),(b)."]

def tenantServiceExample (cost : Nat) : LeasedRealty :=
  {service := ⟨false,false,true,1000,cost,300000⟩, pairedRent := 300000,
   beginningTotal := 2000000, endingTotal := 2000000, beginningPersonal := 300000, endingPersonal := 300000}

theorem tenant_service_one_percent_cliff_and_california_exception :
    qualifyingRentTwice false (tenantServiceExample 2000) = some 594000 ∧
    qualifyingRentTwice false (tenantServiceExample 2001) = some 0 ∧
    qualifyingRentTwice true (tenantServiceExample 2001) = some 600000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
