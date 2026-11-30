import TaxLaw.ExemptionComponents
import TaxLaw.HsaRollover
import TaxLaw.BothParentsMedical

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ExclusionLaw HealthPay

-- One record per category of payment. The plan amounts are net of
-- prior deductions and disqualifications under §105(b).
structure EmployerMedical105 where
  reimbursements : ParentLaw.MedicalRefund
  conditions : HealthInput
  selfEmployed401c : Bool
  employerFunded : Nat
  permanentForEmployeeSpouseDependent : Bool
  byInjuryIgnoringAbsence : Bool
  permanentPayment : Nat
  employeePlan : Bool
  stateSicknessFund : Bool
  plan : Program
  omittedServiceUnder3 : Nat
  omittedAgeUnder25 : Nat
  omittedPartOrSeasonal : Nat
  omittedCollectiveBargainingQualified : Nat
  omittedNonresidentNoUSEarnings : Nat
  requiredAggregationComplete : Bool
  unequalBenefitsAvailable : Bool
  railroadSickness : Nat
  jobInjury : Nat
  publicTrust : Bool
  authorizedByLegislature : Bool
  favorableRuling : Bool
  reimbursedOtherBeneficiaryByJan2008 : Bool
  deriving Repr, ToJson, FromJson

def medicalPayments105 (x : EmployerMedical105) : List EstimateLine :=
  let r := x.reimbursements
  let employee := !x.selfEmployed401c
  let h := employee && !(healthTreatments x.conditions).2.2
  let family := r.selfOrSpouseOrModified152Dependent || r.child152f1Age.any (·<27)
  let permanent := employee && x.permanentForEmployeeSpouseDependent && x.byInjuryIgnoringAbsence
  let plan := metTest (x.employeePlan || x.stateSicknessFund)
  let t := x.plan
  let a := t.employee
  let e := excess t
  let ok := accurate t && employee && t.selfInsured && x.requiredAggregationComplete &&
    (x.unequalBenefitsAvailable || t.groupAllUnequal==0)
  let c := t.eligibility
  let high := ok && highlyPaid a
  let loss := fractionLine high (e.unequal*e.otherDenominator+e.otherNumerator) e.otherDenominator
  let count := numbers ok
  let eligible := ok && openPlan c
  let same := ok && !x.unequalBenefitsAvailable
  let qualified := x.publicTrust && (x.authorizedByLegislature || x.favorableRuling)
  [baseLine employee x.employerFunded,
   baseLine (h && family && r.attributableToAllowedPrior213≤r.qualifyingReimbursements)
     (r.qualifyingReimbursements-r.attributableToAllowedPrior213),
   baseLine permanent x.permanentPayment,metTest x.permanentForEmployeeSpouseDependent,metTest x.byInjuryIgnoringAbsence,
   taxLine false "Repealed.",plan,metTest x.employeePlan,metTest x.stateSicknessFund,plan,
   taxLine permanent "Do not reduce §213 expenses.",taxLine x.selfEmployed401c "Outside employee definition.",
   loss ++ missingEstimate (employee && t.selfInsured && !ok) "Complete aggregated plan counts and reimbursements required.",
   metTest (eligible && same),metTest eligible,metTest same,metTest eligible,
   metTest (ok && openPlan {c with classificationApproved:=false}),metTest (ok && c.classificationApproved),
   count c.count,count x.omittedServiceUnder3,count x.omittedAgeUnder25,count x.omittedPartOrSeasonal,
   count x.omittedCollectiveBargainingQualified,count x.omittedNonresidentNoUSEarnings,
   metTest same,metTest high,metTest (high && a.topFiveOfficer),metTest (high && a.ownershipBps318>1000),
   metTest (high && a.rank≤(a.rankedEmployees+3)/4),metTest t.selfInsured,loss,
   baseLine high e.unequal,fractionLine high e.otherNumerator e.otherDenominator,baseLine high (top t),
   baseLine high (pool t),baseLine high t.groupAllUnequal,
   metTest x.requiredAggregationComplete,taxLine t.selfInsured "Apply implementing regulations.",
   quarterDate high t.planEnds,baseLine (x.jobInjury≤x.railroadSickness) (x.railroadSickness-x.jobInjury),
   taxLine (qualified && x.reimbursedOtherBeneficiaryByJan2008 && h && family) "Retain §105(b) treatment.",
   metTest qualified,metTest (qualified && x.authorizedByLegislature),metTest (qualified && x.favorableRuling),
   metTest (employee && family),metTest employee,metTest family]

structure HealthContribution106 where
  employer : HealthPay.Premium
  details : HealthInput
  account : AccountContribution
  historical : EarlyHSA
  deriving Repr, ToJson, FromJson

def premiumCase106 (x : HealthContribution106) : List EstimateLine :=
  let p := x.employer
  let h := x.details
  let (ltc,product,q) := healthTreatments h
  let typeCode : Nat := match p.coverage with | .archer .. => 1 | .hsa .. => 2 | _ => 0
  let amt := if typeCode==0 && (ltc || q) then 0 else (coverageEffect p).excluded
  let a := p.coveredEmployee && typeCode==1
  let b := p.coveredEmployee && typeCode==2
  let report := employerFiling x.account
  let account := a || b
  let mailed := baseLine (account && report.2.2.isSome) (report.2.2.getD 0)
  let deduct := baseLine account report.2.1
  let cap := if h.insured then h.underlyingCoverage else h.statedCoverage
  let k := x.historical
  let z := testHSA k
  let special := z.isSome
  let yr := z.bind (·.inclusionYear)
  let add := yr.isSome
  let y := yr.getD 0
  [baseLine p.coveredEmployee amt,baseLine a amt,
   taxLine account "Choice alone does not create income.",deduct,mailed,taxLine account "Exclude §4980B purposes.",
   taxLine a "Archer and eligibility under §220.",taxLine a "Check §4980E.",
   baseLine (ltc && p.coveredEmployee && typeCode==0) p.employerAmount,
   metTest (h.benefitPlanReimbursesSpecifiedExpenses && cap<5*h.value),metTest h.benefitPlanReimbursesSpecifiedExpenses,
   metTest (cap<5*h.value),baseLine h.insured cap,baseLine b amt,deduct ++ mailed,taxLine b "Check §4980G.",
   taxLine special "FSA or HRA status preserved.",baseLine special k.amount,baseLine true (min k.balanceSep212006 k.balanceAtTransfer),
   quarterDate (special) k.contribution,metTest k.healthFSAorHRAFirstDistributionByEmployerDirectlyToHSA,
   metTest add,numbers add y ++ baseLine add k.amount,fractionLine add k.amount 10,
   taxLine (special && k.deathOrDisabled72m7) "No recapture.",metTest special,numbers special 13,
   taxLine special "Use §223(c)(1).",taxLine special "Rollover under §223(f)(5).",metTest special,baseLine special k.amount,
   taxLine (special && k.offeredToEveryCoveredEligibleOnEmployerHDHP) "Outside §4980G.",
   taxLine (special && !k.offeredToEveryCoveredEligibleOnEmployerHDHP) "§4980G failure.",
   taxLine product "Medical care.",taxLine q "Not employer coverage."]

def medicalSample105 : EmployerMedical105 :=
  ⟨⟨false,some 26,6000,500⟩,{fivefold 500 with qsehra9831dPaysMedical213d:=false},
   false,7000,true,true,5000,true,false,surgery 100,5,1,2,0,0,true,true,500,10,true,false,true,true⟩

def premiumSample106 : HealthContribution106 :=
  ⟨⟨true,.hsa true 4300,5000⟩,fivefold 500,⟨true,5000,0,4300,5000⟩,
   ⟨true,⟨2011,12,31⟩,1750,1300,1300,some ⟨2012,12,31⟩,false,true⟩⟩

def firstHSA (d : Nat) : EarlyHSA := {premiumSample106.historical with contribution:=⟨2006,12,d⟩}

theorem last_transfer_month_test :
    testHSA premiumSample106.historical = some ⟨1300,some 2012,1300,13000,false⟩ ∧
    testHSA {premiumSample106.historical with firstIneligibleFromMonthOfContribution:=some ⟨2013,1,1⟩}
      = some ⟨1300,none,0,0,false⟩ ∧
    testHSA (firstHSA 19)=none ∧ (testHSA (firstHSA 20)).isSome := by decide

end TaxLaw.IncomeDeductionsLaw
