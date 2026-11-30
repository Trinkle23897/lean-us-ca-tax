import TaxLaw.QualificationThroughCoverage
import TaxLaw.DifferentCatchUpLimits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
structure SimplifiedEmployerPension where
  ira : Bool
  age : Nat
  wages : Nat
  yearsOfLastFive : Nat
  excluded410 : Bool
  satisfiesTopHeavyMinimum : Bool
  requiredWorkersCovered : Bool
  nondiscriminationAndWithdrawal : Bool
  writtenFormula : Bool
  rothWithoutElection : Bool
  salaryReduction : Bool
  establishedBy1996 : Bool
  eligibleTaxablePrivateEmployer : Bool
  reportedHeldAndWithin402g : Bool
  eligiblePriorYear : Nat
  eligibleWorkers : Nat
  elected : Nat
  nhceAverageNumerator : Nat
  nhceAverageDenominator : Nat
  hceElectedAmount : Nat
  otherHCEsPass : Bool
  deriving Repr, FromJson, ToJson

def mustProvideSEP (s : SimplifiedEmployerPension) :=
  !s.excluded410 && s.age ≥ 21 && s.yearsOfLastFive ≥ 3 && s.wages ≥ 750

def highestSarSep (s : SimplifiedEmployerPension) : Option Nat := do
  guard (s.nhceAverageDenominator > 0 && s.nhceAverageNumerator ≤ s.nhceAverageDenominator)
  return (5*s.nhceAverageNumerator*min 350000 s.wages)/(4*s.nhceAverageDenominator)

def permittedSarSep (s : SimplifiedEmployerPension) :=
  s.establishedBy1996 && s.eligibleTaxablePrivateEmployer && s.reportedHeldAndWithin402g &&
    s.eligiblePriorYear ≤ 25 && s.elected ≤ s.eligibleWorkers && 2*s.elected ≥ s.eligibleWorkers &&
    (highestSarSep s).any (fun allowed => s.hceElectedAmount ≤ allowed) && s.otherHCEsPass

def simplifiedPensionQualified (s : SimplifiedEmployerPension) :=
  s.ira && s.satisfiesTopHeavyMinimum && s.requiredWorkersCovered && s.nondiscriminationAndWithdrawal &&
    s.writtenFormula && !s.rothWithoutElection && (!s.salaryReduction || permittedSarSep s)

def simplifiedEmployeeRows (s : SimplifiedEmployerPension) : List Finding :=
  let rule := instructionIf true
  let elective := s.salaryReduction
  let active := instructionIf elective
  let wages := min s.wages 350000
  let largest := highestSarSep s
  let qualified := simplifiedPensionQualified s
  [instructionIf qualified "Treat this eligible account as a SEP.",
   instructionIf qualified "Require coverage, nondiscrimination, withdrawal rights and written allocation.",
   instructionIf s.satisfiesTopHeavyMinimum "Meet 416(c)(2) when top-heavy.",
   instructionIf (mustProvideSEP s) "Contribute for this required worker.",
   countIf (s.age ≥ 21) s.age,
   countIf (s.yearsOfLastFive ≥ 3) s.yearsOfLastFive,
   amountIf (s.wages ≥ 750) 750,
   rule "Omit 410(b)(3)(A) and (C) workers. Treat eligibility for salary reduction contributions as receipt.",
   rule "Avoid favoritism for highly compensated workers.",
   rule "Apply the same employee exclusions.",
   amountIf true wages ++ instructionIf true "Require uniform relationship to capped pay outside the elective arrangement.",
   rule "Allow section 401(l)(2) disparity for nonelective contributions.",
   rule "Ensure withdrawal rights.",
   rule "Prohibit employer retention conditions on employer contributions.",
   rule "Allow employee withdrawals.",
   rule "Write a definite allocation formula.",
   rule "State eligibility to share.",
   rule "Specify how to compute an allocation.",
   active "Permit a salary reduction election under a grandfathered SEP.",
   active "Choose employer deferrals.",
   active "Alternatively receive cash.",
   ratioIf elective s.elected s.eligibleWorkers,
   optionalAmount (if elective then largest else none),
   ratioIf elective s.nhceAverageNumerator s.nhceAverageDenominator,
   ratioIf elective 5 4,
   active "Apply section 401(a)(30) limits.",
   countIf elective s.eligiblePriorYear ++ instructionIf elective "Require at most 25 eligible employees during the preceding year.",
   active "Correct excess as under 401(k)(8) and apply section 4979.",
   optionalAmount (if elective then largest.map (s.hceElectedAmount - ·) else none),
   ratioIf elective s.hceElectedAmount wages,
   amountIf elective s.hceElectedAmount,
   amountIf elective wages,
   active "Restrict eligible employers.",
   active "Exclude state and local governments and their agencies.",
   active "Exclude exempt organizations.",
   active "Require additional Treasury safeguards.",
   active "Follow special reporting rules.",
   active "Hold contributions and earnings until testing is complete.",
   active "Classify highly compensated employees under 414(q).",
   active "Close to new arrangements after 1996. Preserve terms allowing elections in force on December 31, 1996.",
   rule "Require employee election for Roth SEP treatment.",
   rule "Apply definitions also to SEP and SIMPLE reporting.",
   rule "Use employer, employee and owner definitions under 401(c).",
   rule "Use 414(s) pay except for participation under 408(k)(2)(C).",
   rule "Identify the contribution year.",
   rule "Use the calendar year by default.",
   rule "Permit elected employer tax years under Treasury conditions.",
   amountIf true 750 ++ amountIf true 350000 ++ instructionIf true "Index the thresholds under 415(d) and 401(a)(17). Round the minimum increment down in $50 steps.",
   rule "Refer excess contributions to section 4979.",
   rule "Report SEP payments to employees and Treasury as prescribed.",
   rule "Limit SIMPLE employer reporting to the stated exception.",
   rule "Have trustees and issuers provide the employer a yearly arrangement description.",
   rule "Include employer and provider names and addresses.",
   rule "Describe eligibility.",
   rule "Describe benefits.",
   rule "Give election methods and dates.",
   rule "Explain withdrawals and rollovers.",
   rule "Give each employee the description and election notice immediately before the election period."]

def ownerSalaryDeferrals (n : Nat) : SimplifiedEmployerPension :=
  ⟨true,50,180000,5,false,true,true,true,true,false,true,true,true,true,25,24,12,4,100,n,true⟩

theorem grandfathered_sep_needs_half_participation_and_rate_test :
    simplifiedPensionQualified (ownerSalaryDeferrals 9000) = true ∧
    simplifiedPensionQualified (ownerSalaryDeferrals 9001) = false ∧
    simplifiedPensionQualified {ownerSalaryDeferrals 9000 with elected := 11} = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
