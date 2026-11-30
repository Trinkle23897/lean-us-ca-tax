import TaxLaw.EquityAllocation
import TaxLaw.IncrementAndCountyCash

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)

inductive DistrictService1988 where
  | emergency | preventFire | suppressFire | library | park | recreation | lighting
  deriving Repr, ToJson, FromJson, DecidableEq

structure TaxReductionReport where
  reducedOn : Date
  imposedOn : Date
  firstYearForegone : Nat
  attributableBelowJanuary1988 : Nat
  byCourtOrBallot : Bool
  deriving Repr, ToJson, FromJson

def eligibleForgoneTax (ventura : Bool) (year : Nat) (x : TaxReductionReport) :=
  if x.byCourtOrBallot || !x.reducedOn.valid || !x.imposedOn.valid ||
    x.imposedOn.stamp > x.reducedOn.stamp || x.reducedOn.stamp <= 19880101 ||
    year <= Supp.fiscal x.reducedOn then 0
  else if ventura then x.firstYearForegone
  else if x.imposedOn.stamp > 19880101 then 0
  else min x.firstYearForegone x.attributableBelowJanuary1988

structure TaxEquityInputs where
  year : Nat
  city : Allot.City
  -- Reference balances omit excluded areas. Pass-throughs are pre-apportioned.
  currentAreaAssessed : Nat
  eligibleAssessed : Nat
  jurisdictionBaseAfterTEA : Nat
  allInArea : Nat
  areaGrowth : Int
  authorizedFee : Nat
  countyCalculationCost : Nat
  properCityWeight : Nat
  allExclusionsCounty : Nat
  reducedLocalTaxes : List TaxReductionReport
  -- Exclude any separately protected services-for-revenue exchange.
  fireResponsibility9903 : Nat
  districtRevenue : Nat
  district1986 : Nat
  fromPostJuly1994Succession : Nat
  fromLibraryWithdrawal : Nat
  ranchoMirageExchange : Nat
  ranchoFormationInitiated : Option Date
  servicesByJointResolution : Nat
  historicDistrictServices : List DistrictService1988
  hadReceivingRedevelopment1988 : Bool
  deriving Repr, ToJson, FromJson

def electiveLocalReduction (q : TaxEquityInputs) :=
  (q.reducedLocalTaxes.map (eligibleForgoneTax (Allot.ventura q.city) q.year)).sum

def permittedDistrictDeduction (q : TaxEquityInputs) :=
  q.districtRevenue - q.district1986 -
    (if q.year >= 1994 then q.fromPostJuly1994Succession else 0) -
    (if q.year >= 1997 then q.fromLibraryWithdrawal else 0)

def ranchoOnly (q : TaxEquityInputs) :=
  if q.city.name == "Rancho Mirage" &&
      q.ranchoFormationInitiated.any (fun d => d.valid && d.stamp >= 19970306 && Supp.fiscal d <= q.year)
  then q.ranchoMirageExchange else 0

def itemizedEquity (q : TaxEquityInputs) :=
  let additional := if Allot.ventura q.city then 0 else
    q.fireResponsibility9903 + permittedDistrictDeduction q + ranchoOnly q
  {q.city with
    permittedReductions := q.authorizedFee + electiveLocalReduction q + additional
    at1988NoListedServicesNorRevenueProjects := q.historicDistrictServices.isEmpty &&
      !q.hadReceivingRedevelopment1988}

def ordinaryEquityValid (q : TaxEquityInputs) :=
  let x := itemizedEquity q
  q.year >= 1989 && x.incorporated.valid && x.yearsDistributedIncludingNow > 0 &&
    x.yearsDistributedIncludingNow <= q.year-1988 && x.areaCostsReductionsAndOtherAdjustmentsSettled &&
    x.countyGeneralShareJan1988PPM <= 1000000 && q.eligibleAssessed > 0 &&
    q.currentAreaAssessed <= q.eligibleAssessed &&
    q.allInArea > 0 && q.jurisdictionBaseAfterTEA <= q.allInArea &&
    (q.authorizedFee == 0 || (q.allExclusionsCounty > 0 && q.properCityWeight <= q.allExclusionsCounty &&
     q.authorizedFee*q.allExclusionsCounty <= q.countyCalculationCost*q.properCityWeight)) &&
    [x.current,x.year1988].all (fun t => t.paidToAgency <= t.beforeRedevelopment) &&
    q.reducedLocalTaxes.all (fun t => t.reducedOn.valid && t.imposedOn.valid &&
      t.imposedOn.stamp <= t.reducedOn.stamp)

def equityForArea (q : TaxEquityInputs) (ventura eligibleArea : Bool) : List Finding :=
  let x := itemizedEquity q
  let applies := Allot.ventura x == ventura && Allot.qualifies x && q.year >= 1989
  let paid := applies && ordinaryEquityValid q && Allot.eligibleFormula x
  let active := paid && eligibleArea
  let amount := Allot.aidAmount x
  [instructionIf applies "Modify section 96.1 prior allocations." ++ reviewIf (applies && !ordinaryEquityValid q) "Confirm settled cost, area shares and distribution history.",
   shareIf active amount 300 ++ instructionIf active "Exclude formula total from other local agencies' prior aggregate.",
   shareIf paid amount 300,
   shareIf active (amount*q.currentAreaAssessed) (300*q.eligibleAssessed) ++ instructionIf active "Allocate by assessed value and reduce county share within each affected area.",
   ratioIf active q.jurisdictionBaseAfterTEA q.allInArea ++ instructionIf active "Recalculate shares after equity allocation and before increment.",
   signedShare active (q.areaGrowth*q.jurisdictionBaseAfterTEA) q.allInArea,
   instructionIf (active && q.year >= 1990) "Carry equity-adjusted bases to succeeding fiscal years."]

def equityReference (q : TaxEquityInputs) (ventura : Bool) : List Finding :=
  let x := itemizedEquity q
  let applies := Allot.ventura x == ventura
  let threshold := if ventura then 4 else 7
  let base := Allot.allocable x.year1988
  [instructionIf applies "Check incorporation before June 5, 1987 and 1988–89 receipt share. Exclude section 98.1 and Foster City.",
   amountIf applies x.received1988,
   balanceIf applies ((x.year1988.paidToAgency:Int)-x.year1988.qualifyingReturnToOthers),
   amountIf applies base, ratioIf applies x.received1988 base,
   ratioIf applies threshold 100 ++ instructionIf (applies && Allot.qualifies x) "Below strict qualifying threshold." ++
     instructionIf (applies && !Allot.qualifies x) "Ineligible."]

def countEquityPhases (q : TaxEquityInputs) (cap : Nat) (phase : Nat) : Finding :=
  let x := itemizedEquity q
  let funded := Allot.ventura x == (cap == 4) && Allot.eligibleFormula x &&
    ordinaryEquityValid q && min cap x.yearsDistributedIncludingNow == phase
  ratioIf funded phase 100 ++ shareIf funded (Allot.allocable x.current * phase) 100

def currentRedevelopment (q : TaxEquityInputs) (applies : Bool) : List Finding :=
  let current := q.city.current
  [instructionIf applies "Compute tax equity formula for applicable areas.",
   amountIf applies current.beforeRedevelopment ++ instructionIf applies "Include eligible area taxes before redevelopment diversion.",
   amountIf applies current.paidToAgency,
   amountIf applies current.qualifyingReturnToOthers ++
     instructionIf applies "Include specified property, assistance and facility returns to jurisdictions other than city. Recognize continuing statutory pass-throughs."]

structure ClaraReimbursement where
  wouldHaveERAFGrowth : Nat
  actualERAFGrowth : Nat
  thisAdditional : Nat
  allAdditional : Nat
  qualifyingDistributionOrdinal : Nat
  constitutionalTestOne : Bool
  deriving Repr, ToJson, FromJson

def claraReimbursementPct (y : Nat) (s : ClaraReimbursement) :=
  if y < 2006 then 0
  else if y < 2015 || s.constitutionalTestOne then 100
  else 100-20*s.qualifyingDistributionOrdinal

def santaClaraTransfers (q : TaxEquityInputs) (s : ClaraReimbursement) : List Finding :=
  let event := q.year >= 2006 && q.city.county == "Santa Clara"
  let normal := event && (q.year < 2015 || s.constitutionalTestOne)
  let later := event && !normal
  let delta := s.wouldHaveERAFGrowth-s.actualERAFGrowth
  let pct := claraReimbursementPct q.year s
  let debit := delta*s.thisAdditional*pct
  let den := s.allAdditional*100
  let x := itemizedEquity q
  let party := Allot.eligibleFormula x && ordinaryEquityValid q
  let valid := den > 0 && s.thisAdditional <= s.allAdditional &&
    s.actualERAFGrowth <= s.wouldHaveERAFGrowth && 300*debit <= Allot.allocation x*den &&
    (normal || s.qualifyingDistributionOrdinal > 0)
  let net := Allot.allocation x * den - 300*debit
  [instructionIf (q.year >= 2006) "Apply amended rule and repeal of section 98.04.",
   instructionIf normal "Full reimbursement calculation.",
   instructionIf normal "Both county auditor adjustments required.",
   shareIf (normal && party && valid) debit den ++ shareIf (normal && party && valid) net (300*den),
   amountIf (normal && valid) delta ++ instructionIf normal "Increase ERAF.",
   balanceIf event ((s.wouldHaveERAFGrowth:Int) - s.actualERAFGrowth),
   amountIf event s.wouldHaveERAFGrowth,
   amountIf event s.actualERAFGrowth,
   instructionIf later "Use phased percentage of same reimbursement.",
   instructionIf later "Both phased adjustments required.",
   shareIf (later && party && valid) debit den ++ shareIf (later && party && valid) net (300*den) ++ reviewIf (event && party && !valid) "Verify ordinal and statutory additional revenue weights.",
   ratioIf (later && s.qualifyingDistributionOrdinal == 1) 80 100,
   ratioIf (later && s.qualifyingDistributionOrdinal == 2) 60 100,
   ratioIf (later && s.qualifyingDistributionOrdinal == 3) 40 100,
   ratioIf (later && s.qualifyingDistributionOrdinal == 4) 20 100,
   ratioIf (later && s.qualifyingDistributionOrdinal >= 5) 0 100,
   shareIf (later && valid) (pct*delta) 100 ++ instructionIf (later && valid) "Increase ERAF by phased aggregate.",
   instructionIf (normal && q.year >= 2015) "Article XVI section 8(b)(1) year preserves unadjusted reimbursement.",
   balanceIf later ((s.wouldHaveERAFGrowth:Int) - s.actualERAFGrowth)]

def generalEquityCosts (q : TaxEquityInputs) : List Finding :=
  let x := itemizedEquity q
  let eligible := !Allot.ventura x && Allot.eligibleFormula x && ordinaryEquityValid q
  let rule := instructionIf eligible
  [shareIf eligible (q.countyCalculationCost*q.properCityWeight) q.allExclusionsCounty ++ amountIf eligible q.authorizedFee,
   amountIf eligible (x.permittedReductions-q.authorizedFee),
   amountIf eligible q.fireResponsibility9903,
   amountIf eligible (electiveLocalReduction q) ++ rule "Aggregate first-year revenue lost below January 1, 1988 tax levels. Continue annually.",
   rule "Exclude ballot and court changes.",
   amountIf eligible (permittedDistrictDeduction q) ++ rule "Additional council-controlled district revenue over 1986–87.",
   rule "Apply both protections.",
   amountIf (eligible && q.year >= 1994) q.fromPostJuly1994Succession,
   amountIf (eligible && q.year >= 1997) q.fromLibraryWithdrawal,
   amountIf eligible (ranchoOnly q),
   amountIf eligible q.servicesByJointResolution ++ rule "Preserve additional services-for-revenue amounts by joint resolution.",
   amountIf eligible x.schools19116 ++ rule "Add allocated library withdrawal amount under Education Code 19116.",
   amountIf eligible x.excessAppropriations ++ rule "Reduce dollar for dollar at appropriations limit.",
   shareIf eligible (Allot.aidAmount x-Allot.allocation x) 300 ++ rule "Undistributed amount to county.",
   shareIf eligible (Allot.allocation x) 300 ++ amountIf eligible x.withoutFormula ++ rule "Apply ordinary allocation floor before applicable ERAF adjustment.",
   instructionIf (!Allot.ventura x && x.barredFacility98l) "Deny TEA distribution for prior-year facility financing ineligible under amended federal rules."]

def ordinaryTaxEquity (facts : TaxEquityInputs × ClaraReimbursement) : List Finding :=
  let q := facts.1
  let x := itemizedEquity q
  let applicable := !Allot.ventura x && Allot.qualifies x
  let t := x.current
  List.flatten [equityForArea q false true, currentRedevelopment q applicable,
    [balanceIf applicable ((t.paidToAgency : Int)-t.qualifyingReturnToOthers),
     amountIf applicable (Allot.allocable t), shareIf applicable (Allot.nominal x) 300],
    [countEquityPhases q 7 1,
     countEquityPhases q 7 2,
     countEquityPhases q 7 3,
     countEquityPhases q 7 4,
     countEquityPhases q 7 5,
     countEquityPhases q 7 6,
     countEquityPhases q 7 7],
    equityReference q false, generalEquityCosts q, santaClaraTransfers q facts.2]

def cityLedger (ventura : Bool) : TaxEquityInputs :=
  ⟨2025,Allot.charterCity ventura 3800,18000000,75000000,80000,120000,26000,
    1000,12000,2,6,[⟨⟨2018,11,6⟩,⟨2001,2,5⟩,40000,0,false⟩],0,26000,12000,14000,0,
    0,none,25000,[],false⟩

def testOneRefund (testOne : Bool) : ClaraReimbursement :=
  ⟨240000,190000,120000,400000,6,testOne⟩

def claraLedger :=
  let q := cityLedger false
  {q with city := {q.city with county := "Santa Clara"}}

theorem santa_clara_test_one_retains_unadjusted_reimbursement :
    claraReimbursementPct 2025 (testOneRefund false) = 0 ∧
    claraReimbursementPct 2025 (testOneRefund true) = 100 := by decide +kernel

theorem county_equity_rules_treat_later_taxes_differently :
    Allot.allocation (itemizedEquity (cityLedger false)) / 300 = 699000 ∧
    Allot.allocation (itemizedEquity (cityLedger true)) / 300 = 359000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
