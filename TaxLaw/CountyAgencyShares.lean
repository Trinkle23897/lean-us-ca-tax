import TaxLaw.CompanyBusinessTests
import TaxLaw.AreaGrowth
import TaxLaw.SharesOfAddedLevy

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Allot (Actor Receipts)
open California (Date)

structure RevenueJurisdiction where
  role : Actor
  receipts : Receipts
  totalValue : Nat
  exemptionsOtherThanHouseholdAndInventory : Nat
  areasSameCombination : Bool
  -- Pairs of taxable weight and prior factor in parts per million.
  mergedWeights : List (Nat × Nat)
  statePaymentsPerGovernmentCode : Nat
  countyIncrease1979 : Nat
  welfareReduction : Nat
  museumDebt1978 : Nat
  multipleCounties : Bool
  cityAndCounty : Bool
  specialLevyAuthorityOrLibrary1977 : Bool
  organizationOrBoundaryChange : Bool
  functionalConsolidationOtherThanSeveralCounties : Bool
  schoolEntityBoundaryChange : Bool
  applicableSchoolEntitlement : Nat
  educationalExcessWithin42238 : Bool
  deriving Repr, ToJson, FromJson

def chapterAgency (q : RevenueJurisdiction) : Actor :=
  if q.cityAndCounty then .county else q.role

def allocationsVocabulary (q : RevenueJurisdiction) : List Finding :=
  let a := chapterAgency q
  let gov := Allot.localAgency a && (a != .special || q.specialLevyAuthorityOrLibrary1977)
  let edu := Allot.education a
  let covered := gov || edu
  let r := q.receipts
  let changed := q.organizationOrBoundaryChange || q.functionalConsolidationOtherThanSeveralCounties ||
                 q.schoolEntityBoundaryChange
  let weighted := (q.mergedWeights.map fun w => w.1*w.2).sum
  let total := (q.mergedWeights.map Prod.fst).sum
  let rule := instructionIf true
  [rule "These definitions govern chapter 6.",
   instructionIf gov "Local agency.",
   instructionIf covered "Jurisdiction for allocation.",
   instructionIf covered "District under Article XIII A section 1.",
   instructionIf (covered && q.multipleCounties) "Separate the local portion for each county auditor.",
   amountIf (Allot.debt r ≤ r.assessedLevy) (Allot.pool r) ++ reviewIf (Allot.debt r > r.assessedLevy) "Check excluded debt levies against assessed amount.",
   amountIf true r.priorJuly1978VotedDebt ++ rule "Exclude debt approved before July 1, 1978, including designated school rates.",
   amountIf true r.votedTwoThirdsRealtyBondsFromJune4_1986 ++ rule "Exclude later two-thirds voted acquisition and improvement bonds.",
   amountIf true (q.totalValue - q.exemptionsOtherThanHouseholdAndInventory),
   instructionIf q.organizationOrBoundaryChange "Count organization, reorganization or off-commission district boundary changes.",
   instructionIf (q.functionalConsolidationOtherThanSeveralCounties || q.schoolEntityBoundaryChange) "Jurisdictional change for functional exchange or school boundary change.",
   instructionIf edu "School entity.",
   rule "Use the same geographic combination of agencies and schools for a tax rate area.",
   instructionIf changed "Section 99 change makes a new area. May merge matching combinations.",
   ratioIf q.areasSameCombination weighted (total*1000000) ++ instructionIf q.areasSameCombination "May combine using weighted increment factor.",
   instructionIf gov "Compute historical state assistance by kind.",
   amountIf (a == .county) (q.statePaymentsPerGovernmentCode + q.countyIncrease1979 - q.welfareReduction),
   shareIf (a == .city) (8291*q.statePaymentsPerGovernmentCode + 5000*q.museumDebt1978) 10000,
   shareIf (gov && a == .special) (9524*q.statePaymentsPerGovernmentCode) 10000,
   rule "City clerk serves the governing body of city or consolidated city and county.",
   rule "Executive officer serves the local agency formation commission.",
   instructionIf (a == .city) "City by charter or general law.",
   instructionIf (a == .county) "General law, charter or consolidated county.",
   instructionIf (gov && a == .special) "Limited-function agency with levy authority, including authorized zones and Bay Area Air Quality, or qualifying county free library with 1977 levy.",
   instructionIf (edu && q.applicableSchoolEntitlement == 0 && q.educationalExcessWithin42238) "Excess tax school entity under applicable Education Code entitlement and implementation rules."]

structure AdministrationAmounts where
  fiscalStart : Nat
  allocationDate : Date
  role : Actor
  -- Weight computed under 96.1, 100 and Health and Safety Code 33670.
  weight : Nat
  allWeights : Nat
  priorAllowedOfficeCosts : Nat
  priorAppealsAndEqualization : Nat
  priorA87Overhead : Nat
  supplementalAdmin : Supp.Administrative
  former986ReimbursedCents : Nat
  excess7560Cents : Nat
  budgetAppropriation : Nat
  deriving Repr, ToJson, FromJson

-- Result in cents. Item 9100-102-001 is independent of reimbursable costs.
def netPropertyAdmin (q : AdministrationAmounts) :=
  let allowed := (q.priorAllowedOfficeCosts + q.priorAppealsAndEqualization + q.priorA87Overhead)*100
  let surveyed := q.supplementalAdmin.certificationStillValid && Supp.surveyPass q.supplementalAdmin.sampled
  allowed - Supp.allowance q.supplementalAdmin - q.former986ReimbursedCents -
    (if surveyed then 0 else q.excess7560Cents)

def modernAdmin (q : AdministrationAmounts) : List Finding :=
  let applies := q.fiscalStart >= 1990 && q.weight <= q.allWeights && q.allWeights > 0
  let edu := Allot.education q.role || q.role == .educationFund
  let collect := applies && !edu && (q.fiscalStart > 1990 || q.allocationDate.stamp > 19910101)
  let debit := netPropertyAdmin q * q.weight
  let rule := instructionIf applies
  [ratioIf applies q.weight q.allWeights ++ centsIf applies (netPropertyAdmin q) ++ shareIf applies debit (q.allWeights*100),
   shareIf applies (if collect then debit else 0) (q.allWeights*100) ++ instructionIf collect "Debit jurisdiction and credit county.",
   shareIf (applies && edu) (q.weight*q.priorAppealsAndEqualization) q.allWeights ++ instructionIf (applies && edu) "Isolate review-board and hearing-officer amount for intended reimbursement subject to later appropriation.",
   rule "Disregard Government Code 907 for these reductions.",
   rule "Use receipts solely for actual reasonable assessment, equalization, collection and allocation charges.",
   rule "Share county administration burden following Article XIII A.",
   instructionIf (applies && q.fiscalStart ≥ 1992) "Supersede section 95.2.",
   instructionIf (applies && q.fiscalStart ≥ 1993) "Apply throughout fiscal year including 1993–94."]

structure EarlierCountyCharge where
  fiscalBilled : Nat
  priorCostsWithOverhead : Nat
  cityRevenue : Nat
  otherThanCityCountyRevenue : Nat
  allRevenue : Nat
  actualChargeableCosts : Nat
  otherwiseIncreasedAllocation : Nat
  unpaidCountyReimbursement : Nat
  role : Actor
  orderedByBoard : Bool
  deriving Repr, ToJson, FromJson

def foundingAdmin (q : EarlierCountyCharge) : List Finding :=
  let first := q.fiscalBilled == 1990
  let den := q.allRevenue
  let total := q.cityRevenue*q.priorCostsWithOverhead
  let possible := 1990 ≤ q.fiscalBilled && q.fiscalBilled < 1992 && q.orderedByBoard
  let exc := Allot.education q.role && q.fiscalBilled ≥ 1991
  let bill := possible && q.role != .city && q.role != .county && !exc
  [instructionIf first "Add cities' attributable 1989–90 costs to presumed county receipts for 1990–91.",
   shareIf first total den ++ instructionIf first "Assessor, collector and auditor costs include A-87 overhead.",
   shareIf first (total - den*q.actualChargeableCosts) den ++ instructionIf first "Return excess to incorporated cities. Report actual assessment, collection and allocation costs and overhead annually and on request.",
   shareIf first (min q.otherwiseIncreasedAllocation (2*q.unpaidCountyReimbursement)) 2,
   instructionIf first "Recognize counties' disproportionate administrative burden.",
   shareIf possible (q.otherThanCityCountyRevenue*q.priorCostsWithOverhead) den ++ instructionIf bill "Invoice directed jurisdiction for prior services.",
   instructionIf exc "Education owes no invoice for services from 1990–91 on." ++ instructionIf (bill && Allot.education q.role) "Collection for 1989–90 services permitted."]

def blendedJurisdiction : RevenueJurisdiction :=
  ⟨.city,⟨420000,5000,1200,800⟩,42000000,200000,true,[(100,200000),(200,500000)],
    120000,200,0,15000,true,false,false,true,false,false,125000,false⟩

def shareAmongOffices (school : Bool) : AdministrationAmounts :=
  ⟨2025,⟨2025,11,30⟩,if school then .school else .city,2,5,9000,1000,500,countyCostBudget 75,0,0,1500⟩

theorem appropriation_independent_of_county_recovery (q : AdministrationAmounts) (n : Nat) :
    netPropertyAdmin {q with budgetAppropriation := n} = netPropertyAdmin q := rfl

theorem supplemental_cost_already_reimbursed :
    netPropertyAdmin (shareAmongOffices false) = 1000000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
