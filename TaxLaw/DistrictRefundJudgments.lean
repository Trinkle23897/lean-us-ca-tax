import TaxLaw.SegregatedRefundFund
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

inductive InvalidTaxArea where
  | countywide | citywide | other
  deriving DecidableEq, Repr, ToJson, FromJson
inductive LevySuccession where
  | functioning | successor | noSuccessor | disbanded | dissolved | nonfunctioning
  deriving DecidableEq, Repr, ToJson, FromJson
structure MemberJurisdiction where
  whollyInside : Bool
  priorCalendarBurnsCents : Nat
  deriving Repr, ToJson, FromJson
structure SchoolTaxRepayment where
  remainingVerifiedClaimsCents : Nat
  boardTaxRevenuesCents : Nat
  authorityAndCityTaxRevenuesCents : Nat
  schoolTaxRevenuesCents : Nat
  collegeTaxRevenuesCents : Nat
  originalSchoolWeight : Nat
  originalCollegeWeight : Nat
  deriving Repr, ToJson, FromJson
def requiredSchoolFunds (q : SchoolTaxRepayment) :=
  q.remainingVerifiedClaimsCents -
    (q.boardTaxRevenuesCents + q.authorityAndCityTaxRevenuesCents +
     q.schoolTaxRevenuesCents + q.collegeTaxRevenuesCents)
def schoolContribution (q : SchoolTaxRepayment) (school : Bool) : Rat :=
  let numerator := if school then q.originalSchoolWeight else q.originalCollegeWeight
  (requiredSchoolFunds q : Rat)*numerator/(q.originalSchoolWeight + q.originalCollegeWeight)
structure InvalidDistrictFunds where
  levy : ChallengedLevy
  imposedInConformity : Bool
  refundsRemainingCents : Nat
  section6907InterestCents : Nat
  processComplete : Bool
  -- These revenues are paid to the Board after the refund process.
  -- Original impounds under §7275 are accounted for separately.
  laterReceiptsCents : Nat
  status : LevySuccession
  ordinanceDirectsOtherwise : Bool
  area : InvalidTaxArea
  jurisdiction : MemberJurisdiction
  others : List MemberJurisdiction
  boardUnreimbursedCostsLossesAndRefundsCents : Nat
  sanFranciscoEducationalAuthority : Option SchoolTaxRepayment
  deriving Repr, ToJson, FromJson
def memberRevenue (r : MemberJurisdiction) :=
  if r.whollyInside then r.priorCalendarBurnsCents else 0
def priorDistrictRevenue (x : InvalidDistrictFunds) :=
  ((x.jurisdiction :: x.others).map memberRevenue).sum
def memberDistrictShare (x : InvalidDistrictFunds) : Option Rat :=
  if !x.jurisdiction.whollyInside || priorDistrictRevenue x == 0 then none
  else some ((x.laterReceiptsCents : Rat) * memberRevenue x.jurisdiction / priorDistrictRevenue x)
def generalFundRecipients (x : InvalidDistrictFunds) :=
  !x.ordinanceDirectsOtherwise && x.status != .functioning && x.status != .successor
def districtInvalidityRows (key : String) (x : InvalidDistrictFunds) : Plan RegionalEffect :=
  let invalid := invalidDistrictTax x.levy
  let ordinary := invalid && x.imposedInConformity
  let finished := ordinary && x.processComplete
  let residual := finished && generalFundRecipients x
  let county := residual && x.area == .countywide
  let city := residual && x.area == .citywide
  let localArea := residual && x.area == .other && x.jurisdiction.whollyInside
  let share := memberDistrictShare x
  let sf := invalid && x.sanFranciscoEducationalAuthority.isSome
  let r := x.sanFranciscoEducationalAuthority.getD ⟨0,0,0,0,0,0,0⟩
  let split := sf && requiredSchoolFunds r > 0 && r.originalSchoolWeight + r.originalCollegeWeight > 0
  ⟨key,[
    [clause ordinary (chapterFourAccount x.levy)
      (.instruction "No recovery from the state for this invalid conforming levy outside Chapter 4.")],
    [clause invalid sf (.cents (x.refundsRemainingCents+x.section6907InterestCents)),
     clause invalid False (.instruction "Transfer needed levy revenues and §6907 interest to the Board. Segregate in the Retail Sales Tax Fund and follow Chapter 4 as feasible and practical.")],
    [clause finished (generalFundRecipients x || x.ordinanceDirectsOtherwise)
       (.instruction "Transmit later receipts to district or successor under §7271."),
     clause (finished && x.ordinanceDirectsOtherwise) False (.instruction "Apply the ordinance's alternative allocation.")],
    regionalAmount county x.laterReceiptsCents ++ regionalRow county "County general fund.",
    regionalAmount city x.laterReceiptsCents ++ regionalRow city "City general fund.",
    [clause (localArea && share.isSome) False (regionalMoney (share.getD 0)),
     clause localArea False (.instruction "Pay each wholly included jurisdiction's general fund by prior-year Bradley-Burns share."),
     clause (localArea && share.isNone) False (.review "Verify prior-year eligible allocations and denominator.")],
    regionalAmount x.levy.underPart16 x.boardUnreimbursedCostsLossesAndRefundsCents ++ regionalRow x.levy.underPart16
      "District or formation participant must reimburse and indemnify the Board including preparatory costs.",
    [clause sf False (.instruction "Hoogasian Flowers. Pay first from illegal-tax revenues held by the Board. Exhaust those held by the Authority, city and both education districts before charging school funds."),
     clause sf False (.cents (min r.remainingVerifiedClaimsCents r.boardTaxRevenuesCents)),
     clause sf False (.cents (requiredSchoolFunds r)),
     clause split False (regionalMoney (schoolContribution r true)),
     clause split False (regionalMoney (schoolContribution r false)),
     clause (sf && requiredSchoolFunds r > 0 && !split) False
       (.review "Supply the San Francisco Education Financing Authority's original distribution method.")]]⟩
structure ImpoundReview where
  courtRequiredRefundPlan : Bool
  judgmentOfPlanCompliance : Bool
  feesForBeneficiariesCents : Nat
  costsForBeneficiariesCents : Nat
  implementsChapter : Bool
  arbitrary : Bool
  capricious : Bool
  deriving Repr, ToJson, FromJson
def impoundWritRows (key : String) (q : ImpoundReview) : Plan RegionalEffect :=
  let plan := q.implementsChapter && q.courtRequiredRefundPlan
  let order := plan && q.judgmentOfPlanCompliance
  if key == "7279.5" then ⟨key,[[clause plan False
      (.instruction "Board may file a copy of Chapter 4 as proof of plan compliance. Court shall take judicial notice."),
    clause order False (.cents (q.feesForBeneficiariesCents + q.costsForBeneficiariesCents)),
    clause order False (.instruction "Order beneficiary attorney fees and costs paid from levy revenues plus earnings.")]]⟩
  else ⟨key,[regionalRow (q.implementsChapter && q.arbitrary && q.capricious)
      "Review the Board action by writ."]⟩
def invalidCountyExample : InvalidDistrictFunds :=
  ⟨unconstitutionalExample,true,0,0,true,300000,.dissolved,false,.other,⟨true,25⟩,
   [⟨false,80⟩,⟨true,75⟩],200,none⟩
def reviewRepayments : ImpoundReview :=
  ⟨true,true,10000,500,true,true,true⟩
theorem district_remainder_and_school_funds :
    (memberDistrictShare invalidCountyExample).map regionalMoney = some (.cents 75000) ∧
    let p := {invalidCountyExample with
      sanFranciscoEducationalAuthority := some ⟨1800,200,300,400,100,3,1⟩}
    claimAt (decidePlan (districtInvalidityRows "7267" p)) 7 3 = some (.enacted (.cents 600)) ∧
    claimAt (decidePlan (districtInvalidityRows "7267" p)) 7 4 = some (.enacted (.cents 200)) :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
