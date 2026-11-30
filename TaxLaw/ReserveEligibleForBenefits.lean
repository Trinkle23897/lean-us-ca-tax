import TaxLaw.YearOfWelfarePayment

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw

def reserveCapRows (x : BenefitContributions) : List Finding :=
  let q := x.reserve
  let u := q.costsForSafeHarbors
  let r := reserveEffects q.benefits
  let s := x.scope
  let category := accountLimit s
  let free := category == .noAccountCeiling
  let separate := r.separateAccountAndUse
  let g := welfareCostFund x
  let ok := g.isSome
  let ordinary := ok && !free
  let sub := subLimitNow q
  let retiree := ordinary && r.reserve505RequirementMet
  let extra := ordinary && q.healthAssociation2791
  let safe := ordinary && !x.actuarialLimitCertified
  let limits := instructionIf ordinary
  let benefit := instructionIf ok
  let old := instructionIf true
  let taxed := ok && x.program.vehicle != .club7Association9OrTrust17
  [benefit "§419 and §512 qualified asset purposes only.",
   benefit "Disability benefits.",
   benefit "Medical benefits.",
   benefit "Supplemental unemployment or severance.",
   benefit "Life insurance.",
   centsIf ok ((g.map EmployeePlan.allowedAddition).getD 0),
   limits "Apply reasonable needs and special limits.",
   centsIf ordinary ((g.map EmployeePlan.costBasis).getD 0),
   centsIf ordinary q.reasonableUnpaidClaimsExcludingSub,
   centsIf ordinary q.administrationOfThoseClaims,
   centsIf ordinary (lifetimeFundCost q) ++ limits "Level actuarial reserve over working lives with reasonable aggregate assumptions.",
   centsIf retiree q.levelMedicalAtCurrentCost,
   centsIf retiree q.levelRetireeLifeWithinCap,
   centsIf (ordinary && q.noKeyEmployeeNewPlanInterim.isNone) sub,
   centsIf (ordinary && q.noKeyEmployeeNewPlanInterim.isSome) sub,
   centsIf ordinary (individualBenefitLimit (true,q.highThreeDisabilityPay)),
   centsIf ordinary (3*q.highThreeDisabilityPay/4),
   amountIf ordinary 280000,
   centsIf ordinary (individualBenefitLimit (false,0)),
   centsIf safe ((ordinarySafeAccount q).getD 0),
   shareIf safe (175*u.disability) 100000,
   shareIf safe (35*u.medical) 10000,
   centsIf safe sub,
   centsIf safe u.otherRegulatedLimits,
   centsIf extra (nonretireeHealthAllowance q),
   centsIf extra q.currentNonretireeHealthCost,
   centsIf extra q.changeToHealthClaims.natAbs ++ instructionIf (extra && q.changeToHealthClaims < 0) "Reduce reserve base.",
   instructionIf extra "Exclude retiree claims.",
   instructionIf extra "Bona fide association under Public Health Service Act §2791(d)(3).",
   instructionIf separate "Key employee separation required.",
   instructionIf separate "Establish medical and life account.",
   instructionIf separate "Charge postretirement payments against that account only.",
   countIf separate (q.benefits.firstReserveYear.getD 0),
   centsIf separate r.medicalAdditionWithoutCompensationLimit,
   instructionIf q.benefits.everKeyThroughPlanYear "At any time through plan year, §416(i) status.",
   instructionIf (!r.reserve505RequirementMet) "No retirement reserve without §505(b) or collective good-faith finding.",
   centsIf retiree r.lifeWithinCap,
   benefit "Apply benefit definitions.",
   benefit "Both supplemental unemployment and severance covered.",
   benefit "Include §501(c)(17)(D) unemployment compensation.",
   benefit "Include severance.",
   benefit "Include direct or indirect §213(d) medical care.",
   benefit "Include other death benefits.",
   centsIf ok x.qualifiedAccountValueBefore,
   instructionIf free "No account limit.",
   instructionIf (free && s.underCollectiveAgreement) "Separate collectively bargained fund.",
   instructionIf (free && s.employeeOnlyVEBA) "Separate employee-pay-all VEBA.",
   countIf s.employeeOnlyVEBA s.unaggregatedEmployees,
   instructionIf (s.employeeOnlyVEBA && s.refundOnlyFromWholeFundExperience) "No individual refund except based on entire fund experience.",
   instructionIf (category == .outsideSubpart) "Exclude pool without individual-employer experience rating from subpart.",
   instructionIf (s.employers > 1 && s.highestShareBP ≤ 1000) "Statutory multi-employer size test met.",
   countIf true s.employers,
   ratioIf true s.highestShareBP 10000,
   old "Historical initial four-year account increase.",
   old "Apply 80%, 60%, 40%, then 20% to excess.",
   old "Excess is positive difference.",
   old "Use assets at first year-end after July 18, 1984.",
   old "Subtract unadjusted limit for year of increase.",
   old "Require qualified assets already set aside July 18, 1984.",
   centsIf taxed (employerDeemedInclusion x),
   centsIf taxed x.hypothetical512a3,
   instructionIf taxed "Account for attributable employer tax.",
   centsIf taxed x.attributableEmployerTax ++ instructionIf taxed "Employer contributes tax at year end.",
   centsIf taxed (x.fundTax+x.attributableEmployerTax),
   benefit "Aggregate where specified.",
   benefit "Mandatory single fund for individual cost, medical addition and life cap.",
   benefit "Other permitted aggregation by employer election subject to anti-abuse and §4976.",
   benefit "Apply §414(b),(c),(m),(n) analogs.",
   benefit "Regulatory implementation and anti-avoidance authority."]

theorem certification_changes_carry :
    welfareCarry (welfareIllustration false) = some 3170000 ∧
    welfareCarry (welfareIllustration true) = some 1470000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
