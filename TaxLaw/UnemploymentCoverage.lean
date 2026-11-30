import TaxLaw.UnemploymentTaxReturn

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive ReimbursableService where
  | ordinary | religiousBody | minister | elected | legislatureOrJudge | guardService
  | temporaryDisaster | majorAdvisory | limitedAdvisory (usualHours : Nat)
  | electionWorker (payThisYear : Nat) | rehabilitation | shelteredWork | reliefProgram | prison
  deriving DecidableEq, Repr, ToJson, FromJson

def excludedPublicService (government : Bool) : ReimbursableService → Payroll.No3309
  | .ordinary => .none
  | .religiousBody => .religiousSchoolOrChurch
  | .minister => .orderOrMinister
  | .elected | .legislatureOrJudge | .guardService | .temporaryDisaster | .majorAdvisory =>
    if government then .governmentPostExcepted else .none
  | .limitedAdvisory h => if government && h≤8 then .governmentPostExcepted else .none
  | .electionWorker n => if government && n<1000 then .governmentPostExcepted else .none
  | .rehabilitation | .shelteredWork => .rehabilitation
  | .reliefProgram => .workProgram
  | .prison => .inmate

structure NonProfitEmployment where
  job : ReimbursableService
  exemptOnlyAsGovernmentOrCharity : Bool
  governmental : Bool := false
  tribe : Bool := false
  uncorrectedTribalNoticeDays : Option Nat := none
  tribalPaymentBondDefault : Bool := false
  thisYearWeeksWithFour : Nat := 0
  priorYearWeeksWithFour : Nat := 0
  validReimbursementElection : Bool := false
  deriving Repr, ToJson, FromJson

def tribalServiceDefault (x : NonProfitEmployment) :=
  x.tribe && (x.tribalPaymentBondDefault || x.uncorrectedTribalNoticeDays.any (· > 90))

def nonprofitStatus (x : NonProfitEmployment) : Payroll.Reimburse :=
  ⟨x.exemptOnlyAsGovernmentOrCharity && !tribalServiceDefault x,x.governmental,x.tribe,
    x.thisYearWeeksWithFour,x.priorYearWeeksWithFour,excludedPublicService (x.governmental || x.tribe) x.job⟩

def nonprofitUIRows (x : NonProfitEmployment) : TradeRows :=
  let s := nonprofitStatus x
  let publicEntity := x.governmental || x.tribe
  let covered := Payroll.stateService s
  let g := s.excepted==.governmentPostExcepted
  let rehab := s.excepted==.rehabilitation
  let excludes := fun kind => traceIf (s.excepted != .none && x.job==kind) "Statutory exception"
  [[traceIf covered "Cover under §3304"],[traceIf covered "Covered state service"],
   [traceIf (covered && !publicEntity) "Charity"],[traceIf (covered && publicEntity) "Government"],
   [traceIf (covered && x.validReimbursementElection) "Reimburse instead of contributions"],
   [traceIf (s.excepted != .none) "Excepted"],[excludes .religiousBody],[excludes .minister],
   [traceIf g "Government exception"],[excludes .elected],[excludes .legislatureOrJudge],
   [excludes .guardService],[excludes .temporaryDisaster],
   [excludes .majorAdvisory,countIf (g && match x.job with | .limitedAdvisory _ => true | _ => false) 8],
   [valueIf (g && match x.job with | .electionWorker _ => true | _ => false) 1000],
   [traceIf rehab "Facility program"],[excludes .rehabilitation],[excludes .shelteredWork],
   [traceIf rehab "Recipient of services"],[excludes .reliefProgram],[excludes .prison],
   [countIf (!publicEntity) (max x.thisYearWeeksWithFour x.priorYearWeeksWithFour)],
   [traceIf x.tribe "Separate reimbursement elections permitted",
    traceIf (tribalServiceDefault x) "Lose §3306(c)(7) exemption until cured"]]

inductive EmploymentDenial where
  | none | unsuitableStrike | unsuitableTerms | forcedUnion | training | interstate
  | misconduct | fraud | disqualifyingIncome | otherCancellation | pregnancy
  deriving DecidableEq, Repr, ToJson, FromJson

inductive InstructionalPeriod where
  | none | termsOrSabbatical | vacation | sportSeasons
  deriving DecidableEq, Repr, ToJson, FromJson

structure UnemploymentClaim where
  weekAmount : Nat
  firstPeriodLessThanTwoYearsAgo : Bool := false
  soleDenialBasis : EmploymentDenial := .none
  renewedWithoutInterveningWork : Bool := false
  institutionOrSports : InstructionalPeriod := .none
  principalOrTeaching : Bool := false
  workedBeforeAndAssuredAfter : Bool := false
  educationalAgencyEmployer : Bool := false
  onBehalfOfInstitutionOnly : Bool := false
  stateChoosesOptionalDenial : Bool := false
  timelyDeniedOnlyAndNoOfferNextTerm : Bool := false
  alienWithoutRequiredStatusShownByPreponderance : Bool := false
  weeklyWorkPension : Nat := 0
  baseOrChargeableEmployerPlan : Bool := false
  socialSecurityOrRRB : Bool := false
  newServiceAffectsPension : Bool := false
  nonTaxableRollover : Nat := 0
  stateAllowsEmployeeContributionOffset : Nat := 0
  requestFederalWithholding : Bool := false
  deriving Repr, ToJson, FromJson

def disqualificationUI (q : UnemploymentClaim) :=
  q.firstPeriodLessThanTwoYearsAgo || q.renewedWithoutInterveningWork ||
  q.alienWithoutRequiredStatusShownByPreponderance ||
  [EmploymentDenial.misconduct,.fraud,.disqualifyingIncome].contains q.soleDenialBasis

def educationBreak (q : UnemploymentClaim) :=
  (q.institutionOrSports==.termsOrSabbatical || q.institutionOrSports==.vacation) && q.workedBeforeAndAssuredAfter

def reinstatedClaim (q : UnemploymentClaim) :=
  q.institutionOrSports==.termsOrSabbatical && !q.principalOrTeaching &&
    q.timelyDeniedOnlyAndNoOfferNextTerm

def seasonalBar (q : UnemploymentClaim) :=
  (q.workedBeforeAndAssuredAfter && q.institutionOrSports==.sportSeasons) ||
    (educationBreak q && ((q.principalOrTeaching && !q.onBehalfOfInstitutionOnly) ||
      q.stateChoosesOptionalDenial) && !reinstatedClaim q)

def pensionOffsetUI (q : UnemploymentClaim) :=
  if q.baseOrChargeableEmployerPlan && (q.socialSecurityOrRRB || q.newServiceAffectsPension)
  then q.weeklyWorkPension-q.nonTaxableRollover-q.stateAllowsEmployeeContributionOffset else 0

def compensationWeek (q : UnemploymentClaim) :=
  if disqualificationUI q || seasonalBar q then 0 else q.weekAmount-pensionOffsetUI q

structure UniversityTest where
  secondaryQualification : Bool
  legallyAuthorized : Bool
  recognizedDegreeCreditOrTraining : Bool
  publicOrNonprofit : Bool
  deriving Repr, ToJson, FromJson

def higher3304 (x : UniversityTest) :=
  x.secondaryQualification && x.legallyAuthorized && x.recognizedDegreeCreditOrTraining && x.publicOrNonprofit

structure StateCertification where
  status : Payroll.Program
  lawSubmitted : Date
  lawChanged : Bool
  uses : BenefitProgram
  nonprofit : NonProfitEmployment
  claim : UnemploymentClaim
  school : Option UniversityTest := none
  deriving Repr, ToJson, FromJson

def certification3304 (q : StateCertification) :=
  q.status.approved && !Payroll.refuse q.status

def programUIRows (x : StateCertification) : TradeRows :=
  let q := x.claim
  let b := x.uses
  let c := certification3304 x
  let ed := educationBreak q
  let off := q.soleDenialBasis
  let value := compensationWeek q
  let bar := seasonalBar q
  let pro := q.principalOrTeaching
  let good := fun k => traceIf (off==k) "Sole basis cannot disqualify"
  let pay := fun z => valueIf z value
  let institution := fun field => traceIf (x.school.any field) "Institution satisfies condition"
  let requirements := fun name => traceIf x.status.approved name
  let qualified := Payroll.stateService (nonprofitStatus x.nonprofit)
  let debt := b.withdrawal==.offsetDebt || b.withdrawal==.offsetPenaltyInterest
  [[dateIf x.lawSubmitted.valid (California.Statute.plusDays 30 x.lawSubmitted)],
   [requirements "Public offices or approved agencies"],[pay q.firstPeriodLessThanTwoYearsAgo],
   [traceIf b.separateTrustFund "Immediate federal fund deposit"],[traceIf (lawfulUseUI b) "Authorized use"]] ++
   fundUseRows b ++
  [[traceIf debt "Covered unemployment debt"],[traceIf (debt && lawfulUseUI b) "Authorized fees"],
   [traceIf (b.withdrawal==.offsetPenaltyInterest) "Transfer to prescribed account"],
   [pay ([EmploymentDenial.unsuitableStrike,.unsuitableTerms,.forcedUnion].contains off)],
   [good .unsuitableStrike],[good .unsuitableTerms],[good .forcedUnion],[pay qualified],
   [pay (ed && pro && bar)],[pay (ed && !pro)],[pay (ed && !pro && bar)],
   [pay (reinstatedClaim q),traceIf (reinstatedClaim q) "Retroactive timely benefit"],
   [pay (ed && q.institutionOrSports==.vacation)],[pay (ed && q.educationalAgencyEmployer)],
   [pay (ed && q.onBehalfOfInstitutionOnly)],[traceIf (ed && !pro) "Denial discretionary"],
   [traceIf (qualified && x.nonprofit.validReimbursementElection) "Payments in lieu"],
   [pay q.renewedWithoutInterveningWork],[good .training],[good .interstate],[requirements "Combine wages across states"],
   [good .otherCancellation],[requirements "Extended compensation"],[good .pregnancy],
   [pay (bar && q.institutionOrSports==.sportSeasons)],[pay q.alienWithoutRequiredStatusShownByPreponderance],
   [requirements "Uniform information requests"],[traceIf q.alienWithoutRequiredStatusShownByPreponderance "Preponderance"],
   [valueIf true (pensionOffsetUI q),pay true],[valueIf (q.weeklyWorkPension>0) q.weeklyWorkPension],
   [traceIf q.baseOrChargeableEmployerPlan "Base or chargeable employer"],
   [traceIf (q.newServiceAffectsPension || q.socialSecurityOrRRB) "Pension test met"],
   [valueIf true q.stateAllowsEmployeeContributionOffset],[valueIf true q.nonTaxableRollover],
   [requirements "Supply required assistance-program information"],[requirements "Supply new-hire directory information"],
   [requirements "Safeguards"],[requirements "Pay advance interest outside fund"],
   [ratioIf q.requestFederalWithholding value 10],[requirements "Amendment or repeal reserved"],
   [requirements "Notify governor"],[dateIf c ⟨2025,10,31⟩,traceIf (Payroll.refuse x.status) "Withhold certification"],
   [traceIf (!c && x.status.approved) "Prompt governor notice"],[traceIf x.lawChanged "Split period"],
   [countIf x.lawChanged 12],[traceIf x.lawChanged "Different applicable laws"],
   [traceIf x.lawChanged "Use law of each portion"],[institution higher3304],
   [institution (·.secondaryQualification)],[institution (·.legallyAuthorized)],
   [institution (·.recognizedDegreeCreditOrTraining)],[institution (·.publicOrNonprofit)]]

end TaxLaw.BusinessCreditsLaw
