import TaxLaw.AnnualTuitionUses

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ExclusionLaw

namespace TuitionYear
def useLines (x : TuitionYear) : List EstimateLine :=
  let p := x.plan
  let s := x.study
  let state := p.issuer== .stateOrAgency
  let active := recognizedPlan p
  let pay := (deferredBy529 x.payee).2 && active
  let f := x.charge false
  let ca := x.charge true
  let q := (f.map (·.qualifying)).getD 0
  let t := metTest
  let r := x.rollover
  let toAble := r.any (fun r => match r.to with | .eligibleABLE .. => true | _ => false)
  let self := r.any (fun r => r.recipient== .self)
  let ordinary := r.isNone && x.refund.isNone && x.roth.isNone
  let u := fun (k : Bool) => baseLine (k && f.isSome) q
  let g := allocateGift x.gift
  let gift := active && x.gift.contribution2025>0
  let roth := x.roth.isSome
  let kin := kin529 x.changedTo
  let pool := if ordinary then x.studyCost false else none
  let costs := (pool.map netSchool).getD 0
  let split := pool.isSome && s.otherESADistribution>0 && x.payment.total+s.otherESADistribution>costs
  let reportCA := fun (label : String) (value : Savings.Charge → Nat) =>
      taxLine ca.isSome (label ++ toString ((ca.map value).getD 0))
  [taxLine active "Program exempt subject to §511.",t active,t (p.issuer != .other),t active,
   t p.creditsOrCertificatesForQualifiedTuition,t (state && p.individualExpenseSavingsAccount),t active,
   t (!state && p.usExclusiveTrust408a2and5AndDeterminationOrRegulatoryException),
   t p.cashOnly,t p.separateAccountingPerBeneficiary,t (p.maximumInvestmentDirectionsPerCalendarYear≤2),
   t p.noSecurityForLoan,t p.safeguardsAgainstExcessContributions,
   t pay,t (active && (deferredBy529 x.payee).1),t (active && x.payee== .contributorForBeneficiary),
   knownDollars (f.map (·.exemptEarnings)),t gift,t gift,baseLine gift x.gift.contribution2025,
   taxLine gift "Completed present-interest gift outside §2503(e).",
   fractionLine (gift && g.isSome && x.gift.validElectionAsTo>0) ((g.map (·.1)).getD 0) 5,
   knownDollars (f.map (·.taxableEarnings)) ++ reportCA "California taxable earnings $" (·.taxableEarnings) ++
      missingEstimate (pay && f.isNone) "Check dates, eligible amount, allocations and mutually exclusive transfer elections.",
   u ordinary,baseLine (ordinary && f.isSome) s.qualifiedBenefits,
   t (ordinary && s.qualifiedBenefits<x.payment.total),baseLine (ordinary && f.isSome && q==x.payment.total) 0,
   knownDollars (if ordinary && q<x.payment.total then f.map (·.exemptEarnings) else none),
   t (!state && x.year<2004),baseLine ordinary s.qualifiedBenefits,baseLine pool.isSome costs,
   baseLine ordinary s.assistance25A,baseLine ordinary s.usedForCredit25A,
   t split,baseLine split (x.payment.total+s.otherESADistribution),baseLine split costs,
   u split ++ baseLine (split && f.isSome) s.commonCostsToESA,
   u (r.any (fun z => z.daysAfter≤60)),u (self && !toAble),u (r.any (fun z => kin529 z.recipient) && !toAble),
   u toAble,baseLine toAble (if x.year==2025 then 19000 else 20000),
   taxLine kin "Family substitution avoids a distribution.",
   baseLine (self && !toAble && r.any (·.sameBeneficiaryPriorTransferWithin12Months)) 0,
   u x.refund.isSome,u roth,knownDollars (x.roth.map (·.outsideFiveYears)),
   t (x.roth.any (·.unchangedBeneficiaryDirectTransferToOwnRoth)),baseLine roth x.annualRoom,
   knownDollars (x.roth.map (fun z => 35000-z.priorRollovers)),
   taxLine active "Interest alone does not cause estate inclusion.",
   t x.distributionAtDeath,fractionLine (gift && g.isSome) ((g.map (·.2.2)).getD 0) 5,t active,
   t (pay && x.changedTo== .self),
   taxLine (active && x.changedTo != .self && !(kin && x.sameOrHigher))
     "Apply chapters 12 and 13 to the beneficiary substitution.",t x.sameOrHigher,t kin,
   knownDollars (f.map (·.additionalTax)) ++ reportCA "California additional tax $" (·.additionalTax)]

def allowedUses (x : TuitionYear) : List EstimateLine :=
  let s := x.study
  let t := metTest
  let k := s.k
  let result := classroom false {k with date:=x.payment.date}
  let paid := fun (b : Bool) => baseLine (b && result.isSome) (result.getD 0)
  let kind := fun j => paid (k.reason==j)
  let teacher := k.reason== .outsideClasses false true
  let trade := s.trade
  let borrow := min trade.onPrincipalOrInterest221dOfBeneficiaryOrSibling (10000-trade.priorCountedForThatBorrowerLifetime)
  let assigned := payee x
  let who := (x.rollover.map (·.recipient)).getD x.changedTo
  let advanced := s.advanced
  let pc := match advanced with | .qualifyingComputerInternet _ | .sportsGameOrHobbySoftware .. => true | _ => false
  let room := match advanced with | .reasonableRoomBoard true cost invoice => some (cost,invoice) | _ => none
  let c := {s.credential with distribution:=x.payment.date}
  let recognizedValue := recognized false c
  let cost := fun z => knownDollars (if c.costType==z then recognizedValue else none)
  let program := fun z => t (c.training==z && c.award != .other)
  let award := fun z => t (c.award==z)
  [paid k.connectedWithElementaryOrSecondaryEnrollment,kind .tuition,kind .curriculum,
   kind .instructionalMaterials,kind .onlineMaterials,paid teacher,t (teacher && s.tutorHasLicense),
   t (teacher && s.tutorHasTaught),t (teacher && !s.tutorHasLicense && !s.tutorHasTaught),
   kind .standardizedAPAdmissionExam,kind .dualEnrollment,kind (.disabilityTherapy true),
   baseLine true trade.requiredFeesBooksSuppliesOrEquipmentRegisteredCertifiedApprenticeship,
   baseLine true borrow,baseLine true (10000-trade.priorCountedForThatBorrowerLifetime),
   baseLine trade.forSibling152d2B borrow,t trade.forSibling152d2B,
   t (planReport false {x.reporting with rothDistribution:=x.roth.isSome}),
   t (x.roth.isSome && x.reporting.trusteeReportIncludingContributionsDistributionsAndEarningsAsOfDate),
   t (recognizedPlan x.plan),t (deferredBy529 assigned).1,t (assigned== .ordinaryBeneficiary),
   t (assigned== .changedBeneficiary),t (assigned== .governmentOrExemptCharityScholarshipRecipient),
   t (kin529 who),t (who== .spouse),t (who== .other152d2AtoG || who== .sibling152d2B),
   t (who== .spouseOf152d2AtoG),t (who== .firstCousin),
   baseLine x.school x.high,baseLine (advanced== .requiredTuitionFeesBooksSuppliesEquipment) x.high,
   baseLine (advanced== .specialNeedsServiceBySpecialNeedsBeneficiary) x.high,baseLine pc x.high,
   baseLine k.connectedWithElementaryOrSecondaryEnrollment (annualK x.year) ++ baseLine pc x.high,
   baseLine room.isSome x.high,knownDollars (room.map fun r => max r.1 r.2),
   knownDollars (room.map (·.1)),knownDollars (room.map (·.2)),knownDollars recognizedValue,
   taxLine (recognizedPlan x.plan) "Interest is outside debt-financed property under §514.",
   t x.school,t s.institution481,t s.titleIV,
   t (x.payment.date.stamp>20250704),knownDollars recognizedValue,cost .qualifyingAttendanceAs529e3A,
   cost .requiredTestingObtainOrRetain,cost .requiredContinuingMaintain,
   t (c.award != .other && c.training != .unlisted),program .wioa122d,program .weamsOrSuccessor,
   program .reputableExamOrganizationRecognizesPrep,program .secretaryLabor,
   t (c.award != .other),t ([CredentialID.industryAccreditedICEorNCCAorANSI,.industryCOOL,
       .industrySecretaryConsultingLabor].contains c.award),award .industryAccreditedICEorNCCAorANSI,
   award .industryCOOL,award .industrySecretaryConsultingLabor,award .federalRegisteredApprenticeship,
   award .occupationalLicenseOrItsCondition,award .wioa3program122,
   taxLine true "Treasury prescribes implementation and anti-abuse rules."]

def lines (x : TuitionYear) := x.useLines ++ x.allowedUses
end TuitionYear

end TaxLaw.IncomeDeductionsLaw
