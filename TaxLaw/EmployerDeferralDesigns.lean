import TaxLaw.DeferralAndMatchingPercentages
import TaxLaw.SimpleArrangementAndTransition
import TaxLaw.ShelteredAnnuityContributions

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California RetirementLaw

inductive MatchDesign
  | tested | basic | qaca | starter | simple
  deriving Repr, ToJson, FromJson, DecidableEq

structure EducationMatch where
  certifiedQualifyingPayments : Nat := 0
  compensation415 : Nat := 0
  electiveForYear : Nat := 0
  applicable402g : Nat := 23500
  sameRate : Bool := false
  sameEligibleWorkers : Bool := false
  sameVesting : Bool := false
  countAsDeferralWhenPermitted : Bool := false
  deriving Repr, ToJson, FromJson

def uniformStudentMatch (q : EducationMatch) :=
  q.sameRate && q.sameEligibleWorkers && q.sameVesting

def studentLoanPaymentLimit (q : EducationMatch) :=
  min q.certifiedQualifyingPayments (min q.applicable402g q.compensation415 - q.electiveForYear)

def studentMatchDeferrals (q : EducationMatch) :=
  if uniformStudentMatch q && q.countAsDeferralWhenPermitted then studentLoanPaymentLimit q else 0

/-- One eligible employee. Formula-wide comparability and the rest of the roster
    are explicit facts, because a single year's payout cannot prove either. -/
structure EmployerDeferral where
  design : MatchDesign := .tested
  age : Nat := 0
  eligiblePay : Nat := 0
  elective : Nat := 0
  education : EducationMatch := {}
  employerCents : Nat := 0
  nonelective : Bool := false
  allOtherWorkersAndTermsVerified : Bool := false
  uniformPercentages : Bool := false
  noHCEPreferenceOrIncreasingRates : Bool := false
  scheduleCoversEveryTier : Bool := false
  withdrawalAndDisparityTerms : Bool := false
  fullyVestsByYears : Nat := 0
  timelyCompleteNotice : Bool := false
  maximumMatchedDeferralBP : Nat := 600
  otherEmployeeContributions : Bool := false
  starterDeferralsOnly : Bool := false
  noOtherBenefits : Bool := false
  optionalUniformBP : Nat := 0
  simpleEmployer : Option SimpleEmployer := none
  catchUp : Option AtLimit := none
  defaultBP : Nat := 0
  electionBP : Option Nat := none
  planYearsAfterFirstContribution : Nat := 0
  amendmentAfterStart : Option Date := none
  close : Date := ⟨2025,12,31⟩
  nextClose : Date := ⟨2026,12,31⟩
  matchEarlierInYear : Bool := false
  deriving Repr, ToJson, FromJson

def matchedPay401 (x : EmployerDeferral) := min x.eligiblePay 350000

def matchedDeferral401 (x : EmployerDeferral) :=
  x.elective + studentMatchDeferrals x.education

def belowTier (automatic : Bool) (x : EmployerDeferral) :=
  min (100 * matchedDeferral401 x) ((if automatic then 1 else 3) * matchedPay401 x)

def aboveTier (automatic : Bool) (x : EmployerDeferral) :=
  min (100 * matchedDeferral401 x) ((if automatic then 6 else 5) * matchedPay401 x) -
    belowTier automatic x

def requiredHarborMatch200 (automatic : Bool) (x : EmployerDeferral) :=
  2 * belowTier automatic x + aboveTier automatic x

def minimumQacaBP (x : EmployerDeferral) :=
  300 + min 3 (x.planYearsAfterFirstContribution - 1) * 100

def maximumQacaBP (x : EmployerDeferral) :=
  if x.planYearsAfterFirstContribution ≤ 1 then 1000 else 1500

def nonelectiveMinimumPercent (x : EmployerDeferral) : Option Nat :=
  match x.amendmentAfterStart with
  | none => some 3
  | some d =>
    if !d.valid || !x.close.valid || !x.nextClose.valid || x.matchEarlierInYear then none
    else if Home.ordinal d + 30 < Home.ordinal x.close then some 3
    else if d.stamp < x.nextClose.stamp then some 4 else none

def safeHarborDeferral (x : EmployerDeferral) :=
  let automatic := x.design == .qaca
  let rate := !automatic || (x.uniformPercentages && x.defaultBP ≥ minimumQacaBP x &&
    x.defaultBP ≤ maximumQacaBP x)
  let sufficient :=
    if x.nonelective then
      (nonelectiveMinimumPercent x).any (fun n => n * matchedPay401 x ≤ x.employerCents)
    else x.timelyCompleteNotice && x.noHCEPreferenceOrIncreasingRates && x.scheduleCoversEveryTier &&
      2*x.employerCents ≥ requiredHarborMatch200 automatic x
  (x.design == .basic || automatic) && x.allOtherWorkersAndTermsVerified && rate && sufficient &&
    x.withdrawalAndDisparityTerms && x.fullyVestsByYears ≤ (if automatic then 2 else 0)

def starterK (x : EmployerDeferral) :=
  x.design == .starter && x.allOtherWorkersAndTermsVerified && x.starterDeferralsOnly &&
    x.noOtherBenefits && x.uniformPercentages && x.defaultBP ≥ 300 && x.defaultBP ≤ 1500 &&
    x.timelyCompleteNotice && matchedDeferral401 x ≤ starterPlanLimit x.age

def simpleKAmounts (p : EmployerDeferral) : Option EmployerMatchYear := do
  let e ← p.simpleEmployer
  let k ← simpleRule e
  guard (p.design == .simple && p.optionalUniformBP ≤ 1000)
  let ageLimit := p.catchUp.map (fun a => extra25 {a with plan := .simple401k, ageByEnd := p.age, simple := k})
  let base := simpleDollar k
  let upper := base + ageLimit.getD 0
  let pay := matchedPay401 p
  let nonelectivePay := if pay < 5000 then 0 else pay
  let percent := standardPercentages k
  let loan := studentMatchDeferrals p.education
  let required := if p.nonelective then nonelectivePay * percent.2 * 100 else
    min ((p.elective+loan)*10000) (percent.1*100*pay)
  let optional := min (5100*10000) (p.optionalUniformBP*nonelectivePay)
  return ⟨base,upper,loan,required,optional,upper*10000+required+optional,decide (p.elective > upper)⟩

def simplePass401 (p : EmployerDeferral) :=
  p.allOtherWorkersAndTermsVerified && p.timelyCompleteNotice && p.fullyVestsByYears == 0 &&
    p.noOtherBenefits && (simpleKAmounts p).any (fun f => !f.combinedDeferralsTooHigh &&
      p.employerCents == (f.requiredUnits + f.optionalUnits + 50)/100)

def safeMatchACP (x : EmployerDeferral) :=
  simplePass401 x || (safeHarborDeferral x && x.timelyCompleteNotice &&
    x.maximumMatchedDeferralBP ≤ 600 && x.noHCEPreferenceOrIncreasingRates)

def substitutedADP (x : EmployerDeferral) := simplePass401 x || safeHarborDeferral x || starterK x

def simplePlanTerms401 (p : EmployerDeferral) : List Finding :=
  let rule := instructionIf true
  let good := simplePass401 p
  let funding := simpleKAmounts p
  let f := funding.getD default
  [instructionIf good "SIMPLE §401(k) meets ADP.",
   instructionIf good "Required contributions.",
   instructionIf p.noOtherBenefits "Exclusive arrangement.",
   rule "Full vesting under §408(p)(3).",
   rule "Require enumerated funding terms.",
   optionalAmount (funding.map (·.deferralLimit)),
   shareIf (!p.nonelective && funding.isSome) f.requiredUnits 10000,
   shareIf funding.isSome f.optionalUnits 10000,
   rule "No other contribution except statutory rollovers.",
   shareIf (p.nonelective && funding.isSome) f.requiredUnits 10000,
   rule "Use §408(p)(5)(B),(C) timing and election rules.",
   rule "Notify reasonably before sixty-day election window including first eligibility.",
   rule "No concurrent qualified-plan contribution or accrual for service by eligible employees.",
   rule "Import §408(p) definitions.",
   instructionIf (good && p.optionalUniformBP == 0) "Exempt from §416 when allowing required contributions only.",
   rule "Apply higher employer contribution and notice for qualifying elective increase."]

def automaticAndBasic401 (x : EmployerDeferral) : List Finding :=
  let rule := instructionIf true
  let matching := !x.nonelective
  let auto := x.design == .qaca
  let traditional := x.design == .basic && safeHarborDeferral x
  let qaca := auto && safeHarborDeferral x
  let pay := matchedPay401 x
  let stage := x.planYearsAfterFirstContribution - 1
  let amendment := x.amendmentAfterStart.isSome && x.nonelective && (nonelectiveMinimumPercent x).isSome
  let ordinary := amendment && nonelectiveMinimumPercent x == some 3
  let later := amendment && nonelectiveMinimumPercent x == some 4
  [instructionIf traditional "Satisfies ADP safe harbor.",
   instructionIf (traditional && matching) "Match and notice route.",
   instructionIf (traditional && !matching) "Nonelective route.",
   shareIf (!auto && matching) (requiredHarborMatch200 false x) 200,
   shareIf (!auto && matching) (belowTier false x) 100,
   shareIf (!auto && matching) (aboveTier false x) 200,
   rule "HCE rate cannot exceed non-HCE rate at equal deferral.",
   rule "Allow alternative match.",
   rule "Rate cannot increase with deferral percentage.",
   rule "At every deferral rate aggregate amount at least statutory minimum.",
   shareIf (!auto && !matching) (3*pay) 100,
   rule "Give each eligible worker written notice before plan year for matching route.",
   rule "Explain all rights and obligations accurately.",
   rule "Write for average eligible employee.",
   rule "Require distribution restrictions and immediate vesting for all counted contributions.",
   rule "Do not use permitted disparity. Exclude contributions in measuring (l).",
   instructionIf amendment "May adopt nonelective safe harbor after year starts.",
   instructionIf ordinary "Adopt before thirtieth day before close.",
   instructionIf later "Adopt before last day for corrective distributions.",
   instructionIf x.matchEarlierInYear "Previous matching safe harbor eliminates retroactive election.",
   shareIf later (4*pay) 100,
   rule "Can fund for eligible employees through another employer plan.",
   instructionIf qaca "Automatic contribution arrangement satisfies ADP.",
   rule "Qualified automatic plan.",
   instructionIf (qaca && matching) "Automatic match, percentage and notice.",
   instructionIf (qaca && !matching) "Automatic percentage and nonelective funding.",
   ratioIf auto (x.electionBP.getD x.defaultBP) 10000,
   instructionIf x.electionBP.isSome "Affirmative election replaces default.",
   instructionIf (x.electionBP == some 0) "Stop contributions.",
   ratioIf x.electionBP.isSome (x.electionBP.getD 0) 10000,
   ratioIf auto (maximumQacaBP x) 10000,
   ratioIf (auto && stage == 0) 3 100,
   ratioIf (auto && stage == 1) 4 100,
   ratioIf (auto && stage == 2) 5 100,
   ratioIf (auto && stage ≥ 3) 6 100,
   rule "May disregard specified existing electors.",
   rule "Already eligible before effective date here or in predecessor.",
   rule "Participation or opt-out election then effective.",
   rule "Qualifying employer contribution required.",
   shareIf (auto && matching) (requiredHarborMatch200 true x) 200,
   shareIf (auto && !matching) (3*pay) 100,
   rule "Apply HCE parity and alternative matching rules.",
   rule "Automatic safe harbor contributions subject to both requirements.",
   rule "Fully vested after two service years.",
   rule "§401(k)(2)(B) withdrawal limits.",
   rule "Apply exclusion of permitted disparity and other-plan option.",
   rule "Timely written notice before each plan year where required.",
   rule "Accurate and comprehensive statement.",
   rule "Understandable to average employee.",
   rule "Meet automatic notice conditions.",
   rule "Explain opt-out and employee-set rate.",
   rule "Explain default investment if employee choices available.",
   rule "Reasonable election time before first contribution.",
   instructionIf (auto && amendment) "Allow retroactive automatic nonelective amendment.",
   instructionIf (auto && ordinary) "Before thirtieth day prior to close.",
   instructionIf (auto && later) "Before last day for corrective distributions.",
   instructionIf x.matchEarlierInYear "Prior matching treatment bars retroactive change.",
   shareIf (auto && later) (4*pay) 100]

def starterRules401 (x : EmployerDeferral) : List Finding :=
  let rule := instructionIf true
  let starter := starterK x
  let automatic := x.uniformPercentages && x.defaultBP ≥ 300 && x.defaultBP ≤ 1500
  [instructionIf starter "Starter plan meets ADP.",
   rule "Apply starter requirements.",
   rule "Automatic deferrals.",
   rule "Contribution limitations.",
   rule "Automatic election notice.",
   ratioIf automatic x.defaultBP 10000,
   instructionIf x.electionBP.isSome "End default.",
   instructionIf (x.electionBP == some 0) "Opt out.",
   ratioIf x.electionBP.isSome (x.electionBP.getD 0) 10000,
   rule "Uniform rate from 3 through 15 percent.",
   rule "Limit source and amount.",
   rule "Only eligible employee elective contributions.",
   amountIf true (starterPlanLimit x.age),
   amountIf true 6000,
   amountIf (x.age ≥ 50) 1000,
   rule "Determine eligible employer.",
   rule "No concurrent qualified-plan contributions or accruals except specified separate CBA population.",
   rule "Apply §408(p)(10) transition rules.",
   rule "Use §219(g)(5)(A),(B) plans ignoring final sentence.",
   rule "Determine eligible employees.",
   rule "Include §410(a)(1) minimum age and service.",
   rule "Permit §410(b)(3),(4) exclusions."]

def automaticNonelective (notice : Bool) : EmployerDeferral :=
  { design := .qaca, nonelective := true, eligiblePay := 50000, elective := 3000, employerCents := 150000,
    allOtherWorkersAndTermsVerified := true, uniformPercentages := true, defaultBP := 600,
    withdrawalAndDisparityTerms := true, timelyCompleteNotice := notice, noHCEPreferenceOrIncreasingRates := true }

theorem automatic_match_and_basic_have_different_maxima :
    requiredHarborMatch200 true (automaticNonelective true) = 350000 ∧
    requiredHarborMatch200 false (automaticNonelective true) = 400000 := by decide +kernel

theorem automatic_nonelective_acp_requires_separate_notice :
    safeHarborDeferral (automaticNonelective false) = true ∧
    safeMatchACP (automaticNonelective false) = false ∧
    safeMatchACP (automaticNonelective true) = true := by decide +kernel

theorem thirty_day_boundary_requires_extra_percentage_point :
    nonelectiveMinimumPercent {automaticNonelective true with amendmentAfterStart := some ⟨2025,11,30⟩} = some 3 ∧
    nonelectiveMinimumPercent {automaticNonelective true with amendmentAfterStart := some ⟨2025,12,1⟩} = some 4 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
