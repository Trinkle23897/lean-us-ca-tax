import TaxLaw.LifePolicyFacts

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ProtectedLaw Proceeds

structure InsurancePayments101 where
  death : PolicyWriting
  ongoing : OngoingInsurance
  benefit : PaidWhileLiving
  perDiem : Bool
  standards : OverlappingStandards
  officer : SafetyOfficer
  worker : DeceasedWorker
  deriving Repr, ToJson, FromJson

def periodicBeforeDeath (p : InsurancePayments101) : List EstimateLine :=
  let x := p.benefit
  let v := x.viaSaleTo.getD ⟨false,false,false,false,false⟩
  let terminal := statusOf x.patient == .terminal
  let long := statusOf x.patient == .chronic
  let test := v.regularBusiness && !v.stateOfInsuredRequiresLicense
  let benefit := fun k => baseLine k (treatsAsDeath x)
  let providerRule := fun k => taxLine (k && purchaserEligible v) "Eligible settlement provider."
  let provision := fun k => taxLine (test && k && v.standards8And9OrAnalogForChronic) "Settlement standards met."
  let price := fun k => taxLine (test && k && v.priceCompliesWithApplicableModelOrNAICStandards) "Pricing standards met."
  let (f,n,s) := whichRules p.standards
  let standard := fun k => taxLine (long && k) "Apply this care contract standard."
  let allowed := fun k => baseLine (long && k) x.eligibleUnreimbursedExpensesOrRemainingPeriodicAllowance
  [benefit true,benefit terminal,benefit long,benefit x.viaSaleTo.isSome,
   providerRule true,providerRule v.stateLicenseForThisClass,providerRule test,
   providerRule (terminal && test),provision terminal,price terminal,
   providerRule (long && test),provision long,price long,
   benefit long,benefit long,allowed (!p.perDiem),standard (x.medicareTest7702Bb1BIncluding2B && x.allOtherApplicableStandards),
   standard x.medicareTest7702Bb1BIncluding2B,standard x.allOtherApplicableStandards,
   standard x.medicareTest7702Bb1BIncluding2B,standard (f || n || s),standard f,standard n,standard s,
   benefit (long && p.perDiem),allowed p.perDiem,
   taxLine (terminal || long) "Qualifying insured.",taxLine terminal "Certified life expectancy ≤24 months.",
   taxUnless long terminal "Chronically ill.",taxLine long "Use §7702B(c) services.",
   numbers terminal (x.patient.physician1861r1CertifiedExpectedMonthsUntilDeath.getD 0),
   taxLine x.recipientOtherWithSpecifiedBusinessInsurableInterest "Business-interest exception."]

def casualtyBenefits101 (x : InsurancePayments101) : List EstimateLine :=
  let o := x.officer
  let refusal := fun b => taxLine b "Safety officer exclusion barred."
  let amt := officerAmount false o
  let w := x.worker
  let z := byOccupation w
  let known := z.isSome && w.employerByReasonOfEmployeeDeathIncluding401c1
  let workerAmount := fun k => baseLine (known && k) (z.getD 0)
  [baseLine amt.isSome (amt.getD 0),taxLine o.plan401aGovernment "Qualifying plan.",
   baseLine amt.isSome o.portionFromOfficerService,
   refusal (o.intentionalMisconductOrIntendedDeath || o.voluntaryIntoxication || o.grossNegligence || o.payeeContributedSubstantially),
   refusal o.intentionalMisconductOrIntendedDeath,refusal o.voluntaryIntoxication,
   refusal o.grossNegligence,refusal o.payeeContributedSubstantially,
   workerAmount w.victim692d4,baseLine known w.payableWithoutSpecialCircumstance,
   baseLine known w.qualified401aExempt501aIncidentalWithinPayable,
   taxLine known "Employee includes §401(c)(1).",workerAmount w.astronautInLineOfDuty]

def payout101 (x : InsurancePayments101) :=
  insuranceExclusion101 x.death x.ongoing ++ oldPremium101 x.death ++ periodicBeforeDeath x ++
    casualtyBenefits101 x ++ employeesAtIssue101 x.death

def lifeAndLiving : InsurancePayments101 :=
  ⟨employer101,.heldByInsurer true 1600 1950,assignmentBenefit 24,false,⟨true,true,true,true⟩,survivorBefore,
   ⟨⟨2004,1,1⟩,2025,true,false,true,48000,18000,3000⟩⟩

set_option maxRecDepth 10000 in
theorem section101_positions (x : InsurancePayments101) : (payout101 x).length=133 := rfl

end TaxLaw.IncomeDeductionsLaw
