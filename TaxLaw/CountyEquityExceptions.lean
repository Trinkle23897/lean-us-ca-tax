import TaxLaw.TaxEquityLedger

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def acceleratedSample (share : Nat) :=
  let q := cityLedger false
  {q with city := {q.city with county := "Los Angeles", countyGeneralShareJan1988PPM := share,
                               yearsDistributedIncludingNow := 2}}

def expeditedDistribution (q : TaxEquityInputs) :=
  let x := itemizedEquity q
  ordinaryEquityValid q && Allot.eligibleFormula x && Allot.accelerated x &&
    Allot.quick x > 300*(x.withoutFormula + x.permittedReductions)

def losAngelesIndependentCity (q : TaxEquityInputs) : List Finding :=
  let x := itemizedEquity q
  let inLA := Allot.qualifies x && x.county == "Los Angeles"
  let deny := fun service => instructionIf (inLA && q.historicDistrictServices.contains service)
    "District received one-percent levy for this service on January 1, 1988. City ineligible for expedited payment."
  let active := expeditedDistribution q
  let grant := fun i => shareIf (active && min 3 x.yearsDistributedIncludingNow == i)
    (Allot.quick x - 300*x.permittedReductions) 300
  [shareIf active (Allot.allocation x) 300 ++ reviewIf (inLA && !ordinaryEquityValid q) "Verify values, applicable reductions and distribution history.",
   grant 1,
   grant 2,
   grant 3,
   shareIf active (Allot.quick x-Allot.allocation x) 300 ++ amountIf active q.authorizedFee ++ instructionIf active "Allocate residual to county. Limit fee to proportionate actual cost.",
   instructionIf inLA "Check special district, redevelopment and revenue criteria at January 1, 1988.",
   instructionIf (inLA && q.historicDistrictServices.isEmpty) "No listed services funded by a share of the one-percent levy.",
   deny .emergency,
   deny .preventFire,
   deny .suppressFire,
   deny .library,
   deny .park,
   deny .recreation,
   deny .lighting,
   instructionIf (inLA && q.hadReceivingRedevelopment1988) "Redevelopment project received revenue. City ineligible for expedited payment.",
   ratioIf inLA x.countyGeneralShareJan1988PPM 1000000 ++ instructionIf (inLA && x.countyGeneralShareJan1988PPM <= 650000) "County general fund share must exceed 65 percent."]

structure VenturaCityAward where
  equity : TaxEquityInputs
  annexedWithAgreement : Bool
  libraryDetachedWithAgreement : Bool
  agreedIncludingIncrement : Nat
  -- City.current/1988 omit excluded areas. These totals cover the entire agency.
  totalPaidIncludingExcluded : Nat
  totalReturnedByAgency : Nat
  totalPaid1988 : Nat
  totalReturned1988 : Nat
  simiValleyMaintenanceOrImprovementTransfer : Nat
  actualReasonableCost : Nat
  deriving Repr, ToJson, FromJson

def revenueReturnConsistent (taxes : Allot.TaxAreas) (agency returns : Nat) :=
  taxes.paidToAgency <= agency &&
    (if agency == 0 then returns == 0 && taxes.qualifyingReturnToOthers == 0
     else taxes.qualifyingReturnToOthers * agency == returns * taxes.paidToAgency)

def venturaAward (input : VenturaCityAward) : List Finding :=
  let source := input.equity
  let consistent := revenueReturnConsistent source.city.current input.totalPaidIncludingExcluded input.totalReturnedByAgency &&
    revenueReturnConsistent source.city.year1988 input.totalPaid1988 input.totalReturned1988
  let q := {source with city := {source.city with areaCostsReductionsAndOtherAdjustmentsSettled :=
    source.city.areaCostsReductionsAndOtherAdjustmentsSettled && consistent}}
  let x := itemizedEquity q
  let county := Allot.ventura x
  let qualifies := county && Allot.qualifies x
  let applies := qualifies && ordinaryEquityValid q
  let t := x.current
  let full := {q with city := {x with current := {t with qualifyingReturnToOthers := input.totalReturnedByAgency}}}
  let excluded := input.annexedWithAgreement
  let detachedOnly := !excluded && input.libraryDetachedWithAgreement
  let simi := applies && x.name == "Simi Valley" && q.year >= 2012
  let rule := instructionIf applies
  List.flatten [equityForArea q true (!excluded), currentRedevelopment full qualifies,
    [shareIf county (input.totalReturnedByAgency*t.paidToAgency) input.totalPaidIncludingExcluded ++ reviewIf (county && !consistent) "Apportion current and 1988 returns to eligible areas, resolve fractional dollars and verify assessed areas.",
   balanceIf applies ((t.paidToAgency : Int)-t.qualifyingReturnToOthers),
   amountIf applies (Allot.allocable t),
   shareIf applies (Allot.nominal x) 300,
   countEquityPhases q 4 1,
   countEquityPhases q 4 2,
   countEquityPhases q 4 3,
   countEquityPhases q 4 4,
   instructionIf (county && excluded) "Omit covered annexed territory from equity formula.",
   instructionIf (county && input.annexedWithAgreement) "Prescribed percentage for annexation.",
   instructionIf (county && excluded && input.libraryDetachedWithAgreement) "Additional prescribed library detachment percentage.",
   instructionIf (applies && excluded) "Preserve existing agreements.",
   instructionIf (applies && detachedOnly) "Preserve library detachment agreement outside annexed areas.",
   amountIf (applies && excluded) input.agreedIncludingIncrement ++ instructionIf (applies && excluded) "Sections 96.1(a) and 96.5 govern the agreed amount and increment.",
   amountIf (applies && detachedOnly) input.agreedIncludingIncrement ++ shareIf (applies && detachedOnly) (Allot.aidAmount x*q.currentAreaAssessed) (300*q.eligibleAssessed) ++ instructionIf (applies && detachedOnly) "Add equity formula distribution to agreed revenue."],
    equityReference q true,
    [shareIf applies (q.countyCalculationCost*q.properCityWeight) q.allExclusionsCounty ++ amountIf applies q.authorizedFee,
   amountIf applies (electiveLocalReduction q) ++ rule "Continue aggregated first-year foregone revenue reductions.",
   rule "Exclude court decisions and ballot measures.",
   amountIf applies x.excessAppropriations,
   amountIf applies x.withoutFormula ++ shareIf applies (Allot.allocation x) 300,
   amountIf (applies && q.year >= 1994) q.fromPostJuly1994Succession ++ instructionIf (applies && q.year >= 1994) "Protect district succession revenue.",
   amountIf applies q.servicesByJointResolution ++ rule "Preserve additional services-for-revenue amounts under joint resolution.",
   amountIf simi input.simiValleyMaintenanceOrImprovementTransfer ++ instructionIf simi "Protect section 99(c) transfer from city equity reduction.",
   amountIf simi input.actualReasonableCost ++ instructionIf simi "City reimburses auditor.",
   shareIf applies (Allot.aidAmount x-Allot.allocation x) 300 ++ rule "Undistributed equity from eligible areas goes to county."]]

def venturaLibraryArea (annexed : Bool) : VenturaCityAward :=
  let q := cityLedger true
  ⟨{q with city := {q.city with name := "Simi Valley"}}, annexed, true, 150000,
    4800000,800000,24000,4000,16000,260⟩

structure OrangeAllocation1984 where
  year : Nat
  orangeCityExistedAndDidNotLevy1977 : Bool
  cityValue1983 : Nat
  areaValue1983 : Nat
  otherLocalAgencyShare1983 : Nat
  totalOtherAgencyTaxes1983 : Nat
  areaAgencyAfterEquity : Nat
  areaTotalAfterEquity : Nat
  areaIncrement : Int
  countyCosts : Nat
  allQualifyingValues1983 : Nat
  assessedFee : Nat
  deriving Repr, ToJson, FromJson

def orangeInitialBases (x : OrangeAllocation1984) : List Finding :=
  let eligible := x.orangeCityExistedAndDidNotLevy1977
  let applies := eligible && x.year == 1984
  let valid := x.cityValue1983 > 0 && x.areaValue1983 <= x.cityValue1983 &&
    x.cityValue1983 <= x.allQualifyingValues1983 &&
    x.totalOtherAgencyTaxes1983 > 0 && x.otherLocalAgencyShare1983 <= x.totalOtherAgencyTaxes1983 &&
    x.areaTotalAfterEquity > 0 && x.areaAgencyAfterEquity <= x.areaTotalAfterEquity &&
    x.assessedFee*x.allQualifyingValues1983 <= x.countyCosts*x.cityValue1983 &&
    x.assessedFee*1000 <= x.cityValue1983
  let paid := applies && valid
  [instructionIf applies "Modify prior-year section 96.1 figures for fiscal year 1984–85." ++ reviewIf (applies && !valid) "Verify fiscal year balances, cost and allocation percentages.",
   shareIf paid x.cityValue1983 1000 ++ instructionIf paid "Exclude city allocation from other agencies' aggregate.",
   shareIf paid (x.cityValue1983*x.otherLocalAgencyShare1983) (1000*x.totalOtherAgencyTaxes1983) ++ instructionIf paid "Debit other local agencies proportionally within city.",
   shareIf paid (x.cityValue1983-1000*x.assessedFee) 1000,
   shareIf paid x.areaValue1983 1000,
   ratioIf paid x.areaAgencyAfterEquity x.areaTotalAfterEquity,
   signedShare paid (x.areaIncrement*x.areaAgencyAfterEquity) x.areaTotalAfterEquity,
   shareIf (eligible && x.year >= 1985) x.cityValue1983 1000 ++ instructionIf (eligible && x.year >= 1985) "Carry adjusted allocation into subsequent bases before cost deduction.",
   ratioIf eligible 1 1000,
   instructionIf eligible "Qualifying Orange County city under the 1977 levy test.",
   amountIf paid x.assessedFee ++ shareIf paid (x.cityValue1983*x.countyCosts) x.allQualifyingValues1983]

def orangeSample (year : Nat) : OrangeAllocation1984 :=
  ⟨year,true,180000000,12000000,1100000,1600000,12000,90000,2300,4600,360000000,1100⟩

theorem exactly_sixty_five_is_not_enough :
    expeditedDistribution (acceleratedSample 650000) = false ∧
    expeditedDistribution (acceleratedSample 650001) = true := by decide +kernel

theorem ventura_reference_cutoff :
    Allot.qualifies (Allot.charterCity true 3999) = true ∧
    Allot.qualifies (Allot.charterCity true 4000) = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
