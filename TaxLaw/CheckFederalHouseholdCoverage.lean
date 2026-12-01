import TaxLaw.StatutoryCheck

namespace TaxLaw.CheckFederalHouseholdCoverage
open Lean StatutoryCheck

structure Premium where
  singleReturn : Bool
  povertyPercentLine5 : Nat
  creditLine24 : Nat
  advancedLine25 : Nat
  deriving Repr, ToJson, FromJson

def premium (x : Premium) : Outcome (Nat × Nat) :=
  let p := x.povertyPercentLine5
  let limit := if p < 200 then 375 else if p < 300 then 975 else 1625
  let amount := limit * (if x.singleReturn then 1 else 2)
  let excess := x.advancedLine25 - x.creditLine24
  .ordinary (x.creditLine24-x.advancedLine25, if p < 400 then min amount excess else excess)

def premiumLaw (x : Premium) (y : Outcome (Nat × Nat)) :=
  let credit := x.creditLine24-x.advancedLine25
  let excess := x.advancedLine25-x.creditLine24
  let ceiling := if x.povertyPercentLine5 ≥ 400 then excess
    else if x.povertyPercentLine5 ≥ 300 then (if x.singleReturn then 1625 else 3250)
    else if x.povertyPercentLine5 ≥ 200 then (if x.singleReturn then 975 else 1950)
    else if x.singleReturn then 375 else 750
  y = .ordinary (credit,min excess ceiling)

theorem premium_agrees (x : Premium) (y : Outcome (Nat × Nat)) :
    premium x = y ↔ premiumLaw x y := by
  cases a : x.singleReturn <;> simp [premium,premiumLaw,a] <;> grind

def premiumRule := rule premiumLaw premium premium_agrees ⟨false,199,900,2500⟩

structure Hsa where
  family : Bool
  minimumDeductible : Nat
  outOfPocketLimit : Nat
  telehealthBeforeDeductible : Bool
  otherDisqualifyingBenefitOrCoverage : Bool
  eligibleDependentOrMedicare : Bool
  ageAtYearEnd : Nat
  employerContributions : Nat
  ownAndOtherOrdinaryContributions : Nat
  deriving Repr, ToJson, FromJson

def hsa (x : Hsa) : Outcome (Nat × Nat) :=
  let scale := if x.family then 2 else 1
  let hdhp := 1650*scale ≤ x.minimumDeductible && x.outOfPocketLimit ≤ 8300*scale
  if !hdhp || x.otherDisqualifyingBenefitOrCoverage || x.eligibleDependentOrMedicare then .ordinary (0,0)
  else
    let available := (if x.family then 8550 else 4300) +
      (if x.ageAtYearEnd ≥ 55 then 1000 else 0) - x.employerContributions
    .ordinary (available,min x.ownAndOtherOrdinaryContributions available)

def hsaLaw (x : Hsa) (y : Outcome (Nat × Nat)) :=
  let hdhp := if x.family then 3300 ≤ x.minimumDeductible ∧ x.outOfPocketLimit ≤ 16600
    else 1650 ≤ x.minimumDeductible ∧ x.outOfPocketLimit ≤ 8300
  let base := if x.family then (if x.ageAtYearEnd < 55 then 8550 else 9550)
    else (if x.ageAtYearEnd < 55 then 4300 else 5300)
  let room := base - x.employerContributions
  if hdhp ∧ ¬x.eligibleDependentOrMedicare ∧ ¬x.otherDisqualifyingBenefitOrCoverage then
    y = .ordinary (room,min room x.ownAndOtherOrdinaryContributions)
  else y = .ordinary (0,0)

theorem hsa_agrees (x : Hsa) (y : Outcome (Nat × Nat)) :
    hsa x = y ↔ hsaLaw x y := by
  cases f:x.family <;> simp [hsa,hsaLaw,f] <;> grind

def hsaRule := rule hsaLaw hsa hsa_agrees ⟨false,1650,8300,true,false,false,55,200,6000⟩

structure Hctc where
  month : Nat
  otherwiseQualifyingPremium : Nat
  deriving Repr, ToJson, FromJson

def hctc (x : Hctc) : Outcome (Bool × Nat) :=
  let eligible := decide (20250101 + (x.month-1)*100 < 20220101)
  if x.month == 0 || x.month > 12 then .needs "2025 coverage month"
  else .ordinary (eligible, if eligible then 725*x.otherwiseQualifyingPremium else 0)

def hctcLaw (x : Hctc) (y : Outcome (Bool × Nat)) :=
  if 1 ≤ x.month ∧ x.month ≤ 12 then y = .ordinary (false,0)
  else y = .needs "2025 coverage month"

theorem hctc_agrees (x : Hctc) (y : Outcome (Bool × Nat)) :
    hctc x = y ↔ hctcLaw x y := by
  have h : ¬20250101 + (x.month-1)*100 < 20220101 := by omega
  simp [hctc,hctcLaw,h]; grind

def hctcRule := rule hctcLaw hctc hctc_agrees ⟨1,1400⟩

structure Shared where
  citizenNationalOrLawfullyPresent : Bool
  liableAdultMonths : Nat
  liableMinorMonths : Nat
  incomeAboveThreshold : Nat
  nationalPremiumCap : Nat
  deriving Repr, ToJson, FromJson

def shared (x : Shared) : Outcome (Bool × Nat) :=
  let flat := x.liableAdultMonths*0+x.liableMinorMonths*(0/2)
  let rate := x.incomeAboveThreshold*0
  .ordinary (x.citizenNationalOrLawfullyPresent && (x.liableAdultMonths+x.liableMinorMonths > 0), min x.nationalPremiumCap (max flat rate))

def sharedLaw (x : Shared) (y : Outcome (Bool × Nat)) :=
  y = .ordinary (decide (x.citizenNationalOrLawfullyPresent ∧ (x.liableAdultMonths ≠ 0 ∨ x.liableMinorMonths ≠ 0)),0)

theorem shared_agrees (x : Shared) (y : Outcome (Bool × Nat)) :
    shared x = y ↔ sharedLaw x y := by
  have h : (x.liableAdultMonths + x.liableMinorMonths > 0) =
      (x.liableAdultMonths ≠ 0 ∨ x.liableMinorMonths ≠ 0) := by apply propext; omega
  simp [shared,sharedLaw,h]; grind

def sharedRule := rule sharedLaw shared shared_agrees ⟨true,12,18,78000,12500⟩

structure Death where
  proceeds : Nat
  transferForValue : Bool
  carryoverBasisOrNamedTransferee : Bool
  substantialIndependentTie : Bool
  consideration : Nat
  postTransferPayments : Nat
  deriving Repr, ToJson, FromJson

def death (x : Death) : Outcome (Nat × Nat) :=
  let full := !x.transferForValue || (x.carryoverBasisOrNamedTransferee && x.substantialIndependentTie)
  let excluded := if full then x.proceeds else min x.proceeds (x.consideration+x.postTransferPayments)
  .ordinary (excluded,x.proceeds-excluded)

def deathLaw (x : Death) (y : Outcome (Nat × Nat)) :=
  let included := if x.transferForValue ∧ (¬x.substantialIndependentTie ∨ ¬x.carryoverBasisOrNamedTransferee)
    then x.proceeds - x.consideration - x.postTransferPayments else 0
  y = .ordinary (x.proceeds-included,included)

theorem death_agrees (x : Death) (y : Outcome (Nat × Nat)) :
    death x = y ↔ deathLaw x y := by
  simp [death,deathLaw]; grind

def deathRule := rule deathLaw death death_agrees ⟨250000,true,true,false,75000,5000⟩

structure EducationDebt where
  postsecondaryLoanMadeInsuredOrGuaranteedByGovernmentOrEligibleInstitution : Bool
  privateEducationLoan : Bool
  schoolUnderFundingAgreement : Bool
  publicBenefitSchoolOrRefinanceProgram : Bool
  specifiedLenderAndDischargeForServicesToLender : Bool
  released : Nat
  deriving Repr, ToJson, FromJson

def educationDebt (x : EducationDebt) : Outcome (Nat × Nat) :=
  let student := x.postsecondaryLoanMadeInsuredOrGuaranteedByGovernmentOrEligibleInstitution ||
    x.privateEducationLoan || x.schoolUnderFundingAgreement || x.publicBenefitSchoolOrRefinanceProgram
  let allowed := if student && !x.specifiedLenderAndDischargeForServicesToLender then x.released else 0
  .ordinary (allowed,x.released-allowed)

def educationDebtLaw (x : EducationDebt) (y : Outcome (Nat × Nat)) :=
  if x.specifiedLenderAndDischargeForServicesToLender ∨
    (¬x.postsecondaryLoanMadeInsuredOrGuaranteedByGovernmentOrEligibleInstitution ∧
    ¬x.privateEducationLoan ∧ ¬x.schoolUnderFundingAgreement ∧ ¬x.publicBenefitSchoolOrRefinanceProgram)
  then y = .ordinary (0,x.released) else y = .ordinary (x.released,0)

theorem educationDebt_agrees (x : EducationDebt) (y : Outcome (Nat × Nat)) :
    educationDebt x = y ↔ educationDebtLaw x y := by
  simp [educationDebt,educationDebtLaw]; grind

def educationDebtRule := rule educationDebtLaw educationDebt educationDebt_agrees ⟨true,false,false,false,false,12000⟩

theorem telehealth_disregarded (x : Hsa) (covered : Bool) :
    hsa {x with telehealthBeforeDeductible := covered} = hsa x := rfl

theorem repay_and_eligible :
    premium ⟨true,399,100,5000⟩ = .ordinary (0,1625) ∧
    premium ⟨true,400,100,5000⟩ = .ordinary (0,4900) ∧
    hsa ⟨true,3300,16600,true,false,false,55,0,9600⟩ = .ordinary (9550,9550) ∧
    hsa ⟨true,3299,16600,true,false,false,55,0,9600⟩ = .ordinary (0,0) := by decide +kernel

end TaxLaw.CheckFederalHouseholdCoverage
