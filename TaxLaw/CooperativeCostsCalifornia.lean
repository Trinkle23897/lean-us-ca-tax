import TaxLaw.CompanyBusinessTests
import TaxLaw.ProducerAndMemberIncome
import TaxLaw.BusinessExpenses

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CompanyGroupLaw

def farmerAssociations (x : Producer) : List Finding :=
  [optionalAmount (farmDistribution x),
   instructionIf x.cashPropertyOrDisclosedDollarAmount "Include nonpatronage and patronage allocated in cash, property or instruments disclosing dollar amounts." ++
   dateIf x.earnedByYearEnd ⟨2026,9,15⟩]

def otherAssociations (x : OtherMutual) : List Finding :=
  let eligible := x.otherAssociationOrganizedOperatingAsCooperativeOrMutual && !consumerMarket x.products
  let food := match x.products with
    | .food dealer permit resale unknown => (dealer && permit,resale,unknown)
    | _ => (false,false,false)
  let invest := x.creditUnion && x.investment>0 && x.investment≤x.capital14400a-x.loanedToMembers &&
    creditUnionSections.contains x.permittedFinancialCodeSection
  [amountIf true (forMembers x),
   instructionIf (food.1 && (food.2.1 || food.2.2)) "Wholesale food sold to food dealer holding §6066 permit.",
   instructionIf (food.1 && food.2.1) "Resale intended.",
   instructionIf (food.1 && food.2.2) "Disposition uncertain at purchase.",
   amountIf (eligible && invest) x.additionalInvestmentIncome,
   amountIf eligible x.memberCreditUnionReciprocalIncome]

def storeDistributionRows (gas : Bool) (x : Store) : List Finding :=
  let q := documentedRefund gas x
  let common := [
    optionalAmount (q.map (·.amountAfterDocumentation)),
    instructionIf x.writtenInAdvance "Pre-existing obligation in bylaws or written instrument.",
    instructionIf x.earnedAndRatable "Earnings from the patrons receiving the refunds, allocated ratably.",
    dateIf q.isSome x.returnDueWithExtensions ++ optionalAmount (q.map (·.qualifiesUnderAllocationRule))]
  if gas then common ++ [instructionIf (q.any (·.dutyToCertifyWhenClaiming)) "Certify eligibility in the prescribed time and manner." ++
    reviewIf (q.any (·.stillMustCertify)) "Certification outstanding."] else common

structure IndemnityCost where
  licensedIndividual : Bool
  allShareholdersLicensed : Bool
  participating1280 : Bool
  trust12200PhysicianMembersOnly : Bool
  paidYear : Nat
  balanceRemaining : Nat
  comparablePremiumLessEarlierClaims : Nat
  returnedThisYear : Nat
  deductedPartOfRefund : Nat
  nonresidentRefundee : Bool
  withholdingRequiredByRegulation : Option Nat
  membershipRequested : Bool
  deriving Repr, ToJson, FromJson

def physicianTaxpayer (company : Bool) (x : IndemnityCost) :=
  x.participating1280 && (if company then x.allShareholdersLicensed else x.licensedIndividual)

def indemnityDeduction (company : Bool) (x : IndemnityCost) :=
  let eligible := physicianTaxpayer company x && x.trust12200PhysicianMembersOnly && x.paidYear≤2025
  if !eligible then none else some (Expense.coverage
    ⟨true,x.balanceRemaining,x.comparablePremiumLessEarlierClaims,x.paidYear,2025,
      x.returnedThisYear,x.deductedPartOfRefund⟩)

def indemnityRows (company : Bool) (x : IndemnityCost) : List Finding :=
  let q := indemnityDeduction company x
  let report := x.trust12200PhysicianMembersOnly && x.returnedThisYear>0
  let ins := instructionIf
  [optionalAmount (q.map (·.1)),
   ins q.isSome "Consume in the earliest year with independent comparable premium room. Carry through five succeeding years." ++
     optionalAmount (q.map (·.2.1)),
   amountIf report (min x.returnedThisYear x.deductedPartOfRefund),
   ins report "Report to FTB and copy taxpayer in the refund year. Remit required nonresident withholding when designated." ++
     optionalAmount (if report && x.nonresidentRefundee then x.withholdingRequiredByRegulation else none),
   ins true "Apply the statutory payment, taxpayer and trust definitions.",
   ins x.participating1280 "Contribution or assessment under Insurance Code §1280.7.",
   ins (physicianTaxpayer company x) (if company then "Corporation owned by California-licensed physicians and surgeons." else "Licensed physician or surgeon."),
   ins x.trust12200PhysicianMembersOnly "Trust of a qualifying cooperative with only licensed physician and surgeon members.",
   ins x.membershipRequested (if company then "Report corporate members and membership dates." else "Report member names and membership dates."),
   ins true "FTB prescribes implementing regulations."]

def physicianPoolYear (company : Bool) : IndemnityCost :=
  ⟨!company,company,true,true,2020,18000,11000,3000,2300,true,some 203,true⟩

theorem membership_and_last_carry_year :
    farmDistribution (farmAllocation 15) = some 20000 ∧ farmDistribution (farmAllocation 16) = some 14000 ∧
    indemnityDeduction true (physicianPoolYear true) = some (11000,0,2300,true) ∧
    indemnityDeduction false (physicianPoolYear true) = none ∧
    indemnityDeduction false {physicianPoolYear false with paidYear := 2021} = some (11000,7000,2300,true) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
