import TaxLaw.ExpenseWhenIncurred
import TaxLaw.CorporateRiskActivity
import TaxLaw.EquipmentGroup

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Passive

inductive RiskSource where
  | film | farm | lease | well | geothermal | other
  deriving Repr, ToJson, FromJson, DecidableEq

/-- Staff figures are attributable totals. If a qualifying partner, include
    the proportionate partnership activity using the profits interest. -/
structure RiskCompanyFacts where
  largestFiveLastHalfBP : Nat := 0
  holding : Bool := false
  service : Bool := false
  equipment : Bool := false
  controlled : Bool := false
  groupLeases : Nat := 0
  groupGross : Nat := 0
  memberLeases : Nat := 0
  memberGross : Nat := 0
  qualifiedReceipts : List (Bool × Nat × Nat) := []
  priorTwoAndCurrentGroup : List GroupPeriod := []
  staff : Staff := ⟨false,false,false,0,0,0,false,false⟩
  generalPartner : Bool := false
  partnershipHasManager : Bool := false
  profitsBP : Nat := 0
  lossesBP : Nat := 0
  contributionFMV : Nat := 0
  netWorth : Nat := 0
  mediaAsset : Bool := false
  fullyAtRisk : Bool := false
  licensedBroadcast : Bool := false
  offsetHolding : Bool := false
  offsetService : Bool := false
  deriving Repr, ToJson, FromJson

def riskPartner (c : RiskCompanyFacts) :=
  corporatePartner c.generalPartner c.profitsBP c.lossesBP c.contributionFMV c.netWorth

def riskStaff (c : RiskCompanyFacts) : Staff :=
  { c.staff with
    qualifiedCorporatePartnerThroughoutOneManager := riskPartner c && c.partnershipHasManager
    excludedBusiness := excluded c.equipment c.mediaAsset c.fullyAtRisk c.licensedBroadcast }

def ordinaryLessor (c : RiskCompanyFacts) :=
  ordinaryLeasing c.equipment c.groupGross c.groupLeases

def fallbackLeasing (c : RiskCompanyFacts) :=
  specialGroup c.controlled (ordinaryLessor c) c.priorTwoAndCurrentGroup

def exceptedLeasing (c : RiskCompanyFacts) :=
  leasingException c.equipment (fallbackLeasing c) (ordinaryLessor c) c.memberGross c.memberLeases

/-- One already grouped activity. The model also determines which grouping
    tests to use for other activities. In OwnerYear, riskTestApplies denotes
    coverage after vintage/grandfathering tests. Recheck owner criteria here. -/
structure LossAtRisk where
  year : Passive.OwnerYear
  individual : Bool := true
  company : RiskCompanyFacts := {}
  forProfit : Bool := true
  kind : RiskSource := .other
  commonTrade : Bool := true
  selfManages : Bool := false
  partnershipOrS : Bool := false
  managedLossBP : Nat := 0
  firstYear : Nat := 2025
  otherYear : Nat := 2025
  groupingByReg : Option Bool := none
  deriving Repr, ToJson, FromJson

def riskGate (x : LossAtRisk) :=
  let c := x.company
  x.year.riskTestApplies && x.forProfit && (x.individual ||
    corporateRestriction (closeCorporation c.largestFiveLastHalfBP) c.holding c.service
      (exceptedLeasing c) (riskStaff c))

def activityRisk (x : LossAtRisk) := limit { x.year with riskTestApplies := riskGate x }

def corporateRiskDetails (c : RiskCompanyFacts) : List Finding :=
  let close := closeCorporation c.largestFiveLastHalfBP
  let leasing := c.equipment
  let ordinary := ordinaryLessor c
  let special := fallbackLeasing c
  let equipment := close && exceptedLeasing c
  let p := riskStaff c
  let qualifies := close && !c.holding && !c.service && qualified p false
  let partner := riskPartner c
  [instructionIf equipment "Active corporate equipment lessor.",
   instructionIf equipment "Separate equipment leasing.",
   instructionIf equipment "Exempt its losses.",
   ratioIf leasing c.groupLeases c.groupGross ++ instructionIf ordinary "At least half of receipts.",
   instructionIf (leasing && c.controlled) "Aggregate component members.",
   instructionIf special "Qualified leasing group fallback.",
   ratioIf special c.memberLeases c.memberGross ++ instructionIf special "Test 80 percent.",
   instructionIf special "Apply per corporation.",
   instructionIf special "Test all three years.",
   instructionIf special "Three full-time substantially dedicated employees throughout each year.",
   instructionIf special "Five separate equipment leases by qualified members annually.",
   instructionIf special "At least $1 million annual leasing receipts of qualifying members.",
   instructionIf ordinary "Ordinary rule displaces special group.",
   instructionIf (qualifiedMember c.qualifiedReceipts) "Count this qualified leasing member.",
   instructionIf special "Require controlled membership each year.",
   instructionIf special "Require member receipts test each year.",
   instructionIf leasing "Equipment business.",
   instructionIf leasing "Include normal course.",
   instructionIf leasing "Lease §1245 equipment.",
   instructionIf leasing "Related regular purchasing, servicing and selling.",
   instructionIf leasing "Exclude sound masters and like literary, artistic or musical rights.",
   instructionIf leasing "Use §1563 controlled group and component membership.",
   instructionIf qualifies "Active qualifying corporation.",
   instructionIf qualifies "Separate each qualifying business.",
   instructionIf qualifies "Exempt its losses.",
   instructionIf close "Qualified C corporation excludes two classes.",
   instructionIf c.holding "§542 personal holding company excluded.",
   instructionIf c.service "Personal service company excluded.",
   instructionIf close "Apply qualifying business tests.",
   instructionIf p.throughoutAtLeastOneManagingFullTime "One full-time manager throughout final twelve months.",
   countIf close p.nonownersFullTimeThroughout,
   ratioIf close p.expenses162404ExOwnerFamilyPlusBankDepositor163591 p.grossIncluding103IfBank,
   instructionIf (!p.excludedBusiness) "Business outside excluded classes.",
   instructionIf close "Partnership activity.",
   instructionIf partner "Qualified corporate partner.",
   instructionIf c.partnershipHasManager "Full-time manager throughout twelve months.",
   ratioIf (partner && c.partnershipHasManager) c.profitsBP 10000,
   instructionIf close "Qualified corporate interest.",
   instructionIf c.generalPartner "General partner.",
   instructionIf (min c.profitsBP c.lossesBP >= 1000) "At least ten percent profits and losses.",
   amountIf close (min 500000 ((c.netWorth + 9) / 10)),
   amountIf close c.contributionFMV,
   instructionIf close "Exclude owner employee and family compensation from expense ratio.",
   instructionIf close "Banks and §591 institutions.",
   instructionIf close "Include §103 interest.",
   instructionIf close "Count §§163 and 591 depositor deductions.",
   instructionIf p.qualifiedLifeInsurerInsuranceBusiness "Except insurance business from expense ratio.",
   instructionIf close "Use §453B(e)(3) to exclude noninsurance business.",
   instructionIf close "Disregard unearned premiums in §816(a)(2), (c)(2).",
   instructionIf close "Definitions.",
   instructionIf close "Nonowner at most five percent in value throughout under modified §318.",
   instructionIf close "Excluded classes.",
   instructionIf leasing "Equipment leasing.",
   instructionIf c.mediaAsset "Literary, artistic or musical property.",
   instructionIf (c.mediaAsset && c.fullyAtRisk) "Restore where fully exposed including capitalized amounts.",
   instructionIf c.licensedBroadcast "Except licensed or franchised broadcast or similar service.",
   instructionIf close "Affiliated groups.",
   instructionIf close "Aggregate component members subject to special bar.",
   instructionIf close "Consolidating §1504 group.",
   instructionIf close "Includible member corporation.",
   instructionIf (!groupLossShared c.offsetHolding c.offsetService) "Bar offset against another PHC or personal service member."]

def activityRiskDetails (x : LossAtRisk) : List Finding :=
  let applies := riskGate x
  let close := closeCorporation x.company.largestFiveLastHalfBP
  let y := x.year
  let loans := y.newFunds
  let secured := loans.filter nonrecourse
  let r := activityRisk x
  let kind := x.kind
  let named := kind != .other && x.forProfit
  let combined := !named && x.forProfit &&
    group465 x.commonTrade x.selfManages x.partnershipOrS x.managedLossBP x.groupingByReg
  [instructionIf applies "Test loss separately.",
   instructionIf x.individual "Individual.",
   instructionIf (!x.individual && close) "Closely held C corporation.",
   balanceIf applies r.afterRisk ++ amountIf applies r.basisSuspended,
   amountIf applies r.riskSuspended ++ instructionIf (r.riskSuspended > 0) "Carry to succeeding year of same activity.",
   instructionIf (!x.individual) "Apply §542 ownership in last half.",
   instructionIf (!x.individual) "Omit partner attribution in §544(a)(2).",
   instructionIf (!x.individual) "Substitute stock ownership for PHC under §544(a)(4)(A) and (b)(1).",
   balanceIf applies r.riskBefore,
   balanceIf applies y.moneyAndAdjustedPropertyNetAtStart,
   amountIf applies ((loans.map borrowed).sum),
   instructionIf applies "Count ordinary loans only to lawful extent.",
   amountIf applies ((loans.map Borrowing.personalLiability).sum),
   amountIf applies ((loans.map collateral).sum),
   instructionIf (loans.any (·.outsidePropertyFinancedUsingInsideCollateral)) "Remove indirectly inside-secured collateral.",
   instructionIf (loans.any (·.prohibitedInterestLenderAfterExceptions)) "Exclude interested or related lender unless excepted.",
   instructionIf applies "Lending interest alone excepted.",
   instructionIf applies "Shareholder interest alone excepted for corporate borrowing.",
   instructionIf applies "Related person test.",
   instructionIf applies "Use §§267(b),707(b)(1).",
   instructionIf applies "Common control under §52(a) or (b).",
   instructionIf applies "Substitute ten percent for fifty.",
   amountIf applies y.removedOrShielded ++ instructionIf applies "Remove guarantee, stop loss and other protected amounts except qualifying financing.",
   amountIf applies (-r.afterRisk).toNat,
   instructionIf applies "Qualified nonrecourse financing.",
   amountIf applies ((secured.map borrowed).sum),
   instructionIf applies "Require all conditions.",
   instructionIf applies "In holding realty secured by realty used.",
   instructionIf applies "Government lending or guarantee or qualified person.",
   instructionIf applies "No personal liability unless regulations except.",
   instructionIf applies "Debt nonconvertible.",
   instructionIf applies "Partnership share follows §752.",
   instructionIf applies "Persons lending.",
   instructionIf applies "Use §49(a)(1)(D)(iv).",
   instructionIf applies "Permit related person on commercially reasonable, substantially same unrelated terms.",
   instructionIf applies "Test activity.",
   instructionIf applies "Include incidental lodging services and personal property.",
   instructionIf applies "Exclude mineral property.",
   instructionIf named "Enumerated activity for profit.",
   instructionIf (kind == .film) "Film or videotape.",
   instructionIf (kind == .farm) "§464(e) farming.",
   instructionIf (kind == .lease) "Leased §1245 property.",
   instructionIf (kind == .well) "Oil or gas.",
   instructionIf (kind == .geothermal) "Geothermal.",
   instructionIf x.forProfit "Trade or production of income.",
   instructionIf named "Activity unit.",
   instructionIf named "Generally separate.",
   instructionIf named "Each film or videotape.",
   instructionIf named "Each leased or held-for-lease asset.",
   instructionIf named "Each farm.",
   instructionIf named "Each §614 oil or gas property.",
   instructionIf named "Each §614 geothermal property.",
   instructionIf named "Apply individually unless aggregation exception.",
   instructionIf (kind == .lease && x.partnershipOrS) "Within one partnership or S corporation.",
   instructionIf (kind == .lease && x.partnershipOrS) "§1245 leased or held assets.",
   instructionIf (kind == .lease && x.partnershipOrS) "Same placed-in-service taxable year.",
   instructionIf (sameLeaseGroup x.partnershipOrS (kind == .lease) x.firstYear x.otherYear) "Combine both assets.",
   instructionIf named "Apply parallel grouping to paragraph (1) categories as regulations provide.",
   instructionIf (!named && x.forProfit) "Extend to other activities.",
   instructionIf (!named && x.forProfit) "Profit required.",
   instructionIf (!named && x.forProfit) "Beyond enumerated classes.",
   instructionIf combined "Aggregate common trade.",
   instructionIf x.selfManages "Active management.",
   ratioIf x.partnershipOrS x.managedLossBP 10000 ++ instructionIf (x.partnershipOrS && x.managedLossBP >= 6500) "At least 65 percent of loss allocated to active managers.",
   instructionIf (!named && x.forProfit) "Apply regulatory grouping overrides.",
   instructionIf (!named && x.forProfit) "Interested-lender rule only as regulations provide."] ++
   whenPlanApplies (!x.individual) (corporateRiskDetails x.company) ++
  [amountIf applies (-untested y).toNat,
   balanceIf applies r.riskEndBeforeRecapture,
   amountIf applies r.includeNowAndDeductNext,
   amountIf applies r.includeNowAndDeductNext ++ instructionIf (r.includeNowAndDeductNext > 0) "Deduct in this activity next year subject to limitation.",
   amountIf applies (y.relevantPriorRiskReduction - y.previousRecapture),
   amountIf applies y.relevantPriorRiskReduction,
   amountIf applies y.previousRecapture]

def staffThresholdLoss (expenses : Nat) : LossAtRisk :=
  { individual := false
    company := { largestFiveLastHalfBP := 5400, staff := ⟨true,true,false,3,100000,expenses,false,false⟩ }
    year := { normal (-21000) with moneyAndAdjustedPropertyNetAtStart := 12000 } }

def dippingRisk : LossAtRisk :=
  { year := { normal 2000 with
      moneyAndAdjustedPropertyNetAtStart := 5000, removedOrShielded := 24000,
      relevantPriorRiskReduction := 11000, previousRecapture := 2000 } }

theorem expense_ratio_exemption_requires_strictly_more_than_fifteen_percent :
    (activityRisk (staffThresholdLoss 15000)).riskSuspended = 9000 ∧
    (activityRisk (staffThresholdLoss 15001)).riskSuspended = 0 := by decide +kernel

theorem negative_risk_cannot_recapture_same_loss_twice :
    (activityRisk dippingRisk).riskEndBeforeRecapture = -17000 ∧
    (activityRisk dippingRisk).includeNowAndDeductNext = 9000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
