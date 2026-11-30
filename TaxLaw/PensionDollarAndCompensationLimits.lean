import TaxLaw.CompanyBusinessTests
import TaxLaw.ProfitSharing
import TaxLaw.PublicServiceCredits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw

inductive DBEmployerClass where
  | privateEmployer | multi | stateOrTribe | otherGovernment | church
  | rural (allMaintainers cooperatives : Nat) (optsOut testedHighCompensation : Bool)
  deriving DecidableEq, Repr, ToJson, FromJson

def governmentalLimit (k : DBEmployerClass) := k == .otherGovernment || k == .stateOrTribe

def exemptRuralLimit : DBEmployerClass → Bool
  | .rural n k elect highly => 1<n && k ≤ n && 85*n ≤ 100*k && !elect && !highly
  | _ => false

structure BenefitCeiling where
  sponsor : DBEmployerClass := .privateEmployer
  straightLifeAnnual : Nat
  highestPriorRetirementPayout : Nat := 0
  actualRetirementPayout : Nat
  everInEmployerDCPlan : Bool
  compensationConsecutiveYears : List Nat
  postSeparationAdjustedAverage : Option Nat := none
  participationMonths : Nat
  serviceMonths : Nat
  ageMonths : Nat
  mandatoryPilotAgeAfterServiceTo60 : Option Nat := none
  creditedSafetyOrArmedYears : Nat := 0
  publicDisabledOrSurvivor : Bool := false
  protectedPre1990Benefit : Nat := 0
  timelyGovernmentElectionInForce : Bool := false
  equivalent2025DollarCapAtStartAge : Option Nat := none
  interestBP : Nat := 500
  ratePreserving105BP : Nat := 0
  eligible408pEmployer : Bool := false
  bargainingParticipantAllSevenTests : Bool := false
  includesChurchHighlyCompensatedBenefit : Bool := false
  evidenceOfAggregationEquivalenceAndAdjustments : Bool
  deriving Repr, ToJson, FromJson

def consecutiveThreeSum : List Nat → Nat
  | a::b::c::rest => max (a+b+c) (consecutiveThreeSum (b::c::rest))
  | xs => xs.sum

def highYearsNumerator (x : BenefitCeiling) : Nat × Nat :=
  match x.postSeparationAdjustedAverage with
  | some b => (b,1)
  | none => (consecutiveThreeSum x.compensationConsecutiveYears,min 3 x.compensationConsecutiveYears.length)

def publicSpecialBenefit (x : BenefitCeiling) :=
  governmentalLimit x.sponsor && x.publicDisabledOrSurvivor

def proratingMonths (x : BenefitCeiling) (months : Nat) :=
  if publicSpecialBenefit x then 120 else max 12 (min 120 months)

def testAnnualCompensation (x : BenefitCeiling) :=
  !governmentalLimit x.sponsor && x.sponsor != .multi && !exemptRuralLimit x.sponsor &&
    !(x.sponsor == .church && !x.includesChurchHighlyCompensatedBenefit) &&
    !x.bargainingParticipantAllSevenTests

def safetyExemption (x : BenefitCeiling) :=
  x.sponsor == .stateOrTribe && x.creditedSafetyOrArmedYears ≥ 15 && !x.timelyGovernmentElectionInForce

def pilotStartAge (x : BenefitCeiling) :=
  ((x.mandatoryPilotAgeAfterServiceTo60.filter (fun n => 60 ≤ n && n < 62)).getD 62)

def earlierPensionStart (x : BenefitCeiling) :=
  x.ageMonths < 12*pilotStartAge x && !safetyExemption x && !publicSpecialBenefit x

def smallPension (x : BenefitCeiling) :=
  !x.everInEmployerDCPlan &&
    120 * max x.highestPriorRetirementPayout x.actualRetirementPayout ≤
      10000 * proratingMonths x x.serviceMonths

def annuityMaximum415 (x : BenefitCeiling) : Option Nat := do
  guard x.evidenceOfAggregationEquivalenceAndAdjustments
  let need := earlierPensionStart x || x.ageMonths > 780
  let allowance ← if need then x.equivalent2025DollarCapAtStartAge else some 280000
  let half := x.sponsor != .multi && x.bargainingParticipantAllSevenTests
  let limit := allowance * proratingMonths x x.participationMonths / (if half then 240 else 120)
  let high := highYearsNumerator x
  let elected := x.timelyGovernmentElectionInForce && x.sponsor == .stateOrTribe
  guard (!testAnnualCompensation x || high.2 > 0)
  let dollar := if testAnnualCompensation x then
      min limit (high.1 * proratingMonths x x.serviceMonths / (high.2*120)) else limit
  return max dollar (if elected then x.protectedPre1990Benefit else 0)

def annualBenefitFailure (x : BenefitCeiling) : Option Nat :=
  if smallPension x && x.evidenceOfAggregationEquivalenceAndAdjustments then some 0
  else (annuityMaximum415 x).map (x.straightLifeAnnual-·)

def definedBenefitLimitRows (x : BenefitCeiling) : List Finding :=
  let half := x.sponsor != .multi && x.bargainingParticipantAllSevenTests
  let rate := if x.eligible408pEmployer then 0 else x.ratePreserving105BP
  let gov := governmentalLimit x.sponsor
  let safe := safetyExemption x
  let publicSpecial := publicSpecialBenefit x
  let school := exemptRuralLimit x.sponsor
  let high := highYearsNumerator x
  let short := !publicSpecial && x.participationMonths < 120
  let publicElection := gov && x.timelyGovernmentElectionInForce
  let cap := annuityMaximum415 x
  let ga := instructionIf publicElection
  let collective := instructionIf half
  let co := instructionIf school
  let rule := instructionIf true
  [optionalAmount cap ++ reviewIf (annualBenefitFailure x).isNone "Verify actuarial form, age equivalent, service, caps and compensation.",
   amountIf true 280000,
   shareIf (testAnnualCompensation x && high.2 > 0) high.1 high.2,
   amountIf true x.straightLifeAnnual ++ rule "Straight life annuity excluding ancillary, employee and rollover elements.",
   rule "Adjust other forms. Exclude unrelated ancillary benefits and qualified joint survivor component.",
   optionalAmount (x.equivalent2025DollarCapAtStartAge.filter (fun _ => earlierPensionStart x)),
   optionalAmount (x.equivalent2025DollarCapAtStartAge.filter (fun _ => x.ageMonths > 780)),
   ratioIf true (max 500 x.interestBP) 10000 ++ rule "Lower rate bound for early or ordinary equivalence.",
   ratioIf true (max 550 (max x.interestBP rate)) 10000 ++ rule "Lower bound for §417(e)(3) form.",
   ratioIf true 550 10000,
   ratioIf (!x.eligible408pEmployer) x.ratePreserving105BP 10000,
   ratioIf true x.interestBP 10000,
   ratioIf (x.ageMonths > 780) (min 500 x.interestBP) 10000 ++ rule "Upper bound for late dollar adjustment.",
   rule "Apply cost-of-living increases only in their effective years.",
   rule "Use applicable §417(e) mortality table.",
   instructionIf x.eligible408pEmployer "Disregard 105 percent test.",
   rule "Apply employer size under §408(p)(2)(C)(i).",
   instructionIf safe "Omit early age reduction.",
   instructionIf safe "Qualified public safety participant.",
   instructionIf (x.sponsor == .stateOrTribe) "State, tribal government or political subdivision.",
   countIf safe x.creditedSafetyOrArmedYears,
   instructionIf safe "Count qualifying full-time police or fire service.",
   instructionIf safe "Count U.S. Armed Forces service.",
   instructionIf publicSpecial "Omit early and short participation reductions.",
   instructionIf publicSpecial "Covers disability from personal injury or sickness.",
   instructionIf publicSpecial "Covers governmental death benefits.",
   shareIf (high.2 > 0) high.1 high.2 ++ rule "Highest consecutive three or fewer years. For self-employment restore §911.",
   instructionIf (smallPension x) "Meets small-benefit shelter.",
   amountIf true (10000*proratingMonths x x.serviceMonths/120) ++ rule "Test actual all-plan payments including prior years.",
   instructionIf x.everInEmployerDCPlan "Prior DC participation defeats shelter.",
   ratioIf short (proratingMonths x x.participationMonths) 120,
   countIf short x.participationMonths,
   countIf short 120,
   ratioIf true (proratingMonths x x.serviceMonths) 120,
   ratioIf true 1 10,
   rule "Test benefit structure changes separately as prescribed.",
   rule "Coordinate converted limits.",
   rule "§401(a)(4) defined contribution benefits.",
   rule "§401(a)(4) defined benefit contributions.",
   rule "§414(k) benefits and contributions.",
   rule "Use prescribed consistent computations.",
   instructionIf half "No high-three test on qualifying nonmultiemployer bargaining plan.",
   collective "Maintained under collective bargaining agreement.",
   collective "At least 100 participants throughout.",
   collective "Formula solely service, years, retirement age and date.",
   collective "Fully vested by four years.",
   collective "Entry within 60 consecutive service days.",
   amountIf half 140000 ++ collective "Exclude above-average three years in prior ten and other employer plan periods.",
   rule "Use statutory Social Security retirement age.",
   rule "Ignore age increase factor.",
   countIf true 62,
   countIf x.mandatoryPilotAgeAfterServiceTo60.isSome (pilotStartAge x),
   rule "Pilot separating before 60 remains under ordinary rule.",
   amountIf publicElection x.protectedPre1990Benefit ++ ga "Ignore amendments after October 14, 1987.",
   ga "Participation began before 1990.",
   ga "Require all-employer timely election and displace safety exception.",
   rule "Timely revocation applies retroactively. Include payment in year and allocate elected-period amounts back for limits.",
   instructionIf (gov || x.sponsor == .multi || (x.sponsor == .church && !x.includesChurchHighlyCompensatedBenefit)) "Compensation limit excepted. Church highly compensated benefit test considers all benefits.",
   co "Eligible non-highly-compensated cooperative employee escapes compensation test.",
   co "Compare year of termination.",
   co "Compare year distributions begin.",
   co "Test earlier year and five preceding years.",
   co "Verify cooperative status.",
   ratioIf school 85 100 ++ co "More than one employer. Count specified rural cooperatives or national association.",
   co "No employer opt-out.",
   co "Apply Treasury implementation."]
end TaxLaw.CorporateEarningsLaw
