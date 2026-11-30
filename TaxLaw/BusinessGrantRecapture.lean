import TaxLaw.NonTaxDebtCollection
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
structure CompetesGrantProject where
  newCaliforniaAnnualFullTimeEquivalentJobs : Nat
  californiaInfrastructureConstructionOrRenovationDollars : Nat
  projectMonths : Nat
  createsJobsOrInvestmentsInHighPovertyOrHighUnemploymentArea : Bool
  competingTaxCreditAwardForSameJobsOrInvestments : Bool
  deriving Repr, ToJson, FromJson
def eligibleCompetesProject (p : CompetesGrantProject) :=
  p.newCaliforniaAnnualFullTimeEquivalentJobs ≥ 500 ||
    (p.californiaInfrastructureConstructionOrRenovationDollars ≥ 10000000 && p.projectMonths ≤ 60) ||
    p.createsJobsOrInvestmentsInHighPovertyOrHighUnemploymentArea
inductive BusinessGrantBasis where
  | approvedUnder12100_82_5 | approvedUnder12100_91_5 | approvedUnder12100_97
  | approvedUnder18410_2 (project : CompetesGrantProject)
  | other
  deriving Repr, ToJson, FromJson
inductive GrantAuthority where
  | calOSBA | goBiz | competesCommittee | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure BusinessRecovery where
  day : Date
  basis : BusinessGrantBasis
  approvingAuthority : GrantAuthority
  recommendedCents : Nat
  actuallyApprovedCents : Option Nat
  transmittingAgency : GrantAuthority
  listProvidedToFTB : Bool
  previouslyCollectedCents : Nat
  incomePartOverpaymentsCents : Nat
  otherStatePayablesCents : Nat
  controllerElectsLawfulOffsetCents : Nat
  interest : ReferralInterest
  deriving Repr, ToJson, FromJson
def originGrant : String → DueProcess.Source
  | "19294" => .smallBusiness | "19295.1" => .sickLeave | _ => .competes
def grantBasisAgrees (src : DueProcess.Source) : BusinessGrantBasis → Bool
  | .approvedUnder12100_82_5 | .approvedUnder12100_91_5 => src == .smallBusiness
  | .approvedUnder12100_97 => src == .sickLeave
  | .approvedUnder18410_2 p => src == .competes && eligibleCompetesProject p
  | .other => false
def activeGrantRecovery (src : DueProcess.Source) (x : BusinessRecovery) :=
  x.day.valid && x.day.stamp ≥ (if src == .sickLeave then 20220929 else 20210923) &&
    DueProcess.available src x.day && grantBasisAgrees src x.basis
def approvalOffice : DueProcess.Source → GrantAuthority
  | .smallBusiness => .calOSBA | .sickLeave => .goBiz | .competes => .competesCommittee | _ => .other
def reportingOffice (src : DueProcess.Source) : GrantAuthority :=
  if src == .smallBusiness then .calOSBA else .goBiz
def grantRecovered (src : DueProcess.Source) (x : BusinessRecovery) : Option Nat := do
  guard (activeGrantRecovery src x && x.approvingAuthority == approvalOffice src)
  let amount ← x.actuallyApprovedCents
  guard (amount ≤ x.recommendedCents)
  return amount
def businessGrantOffsets (x : BusinessRecovery) (balance : Nat) :=
  let required := min balance x.incomePartOverpaymentsCents
  let optional := min (balance-required) (min x.otherStatePayablesCents x.controllerElectsLawfulOffsetCents)
  (required,optional,balance-required-optional)
theorem business_grant_balance (x : BusinessRecovery) (balance : Nat) :
    let (required,discretionary,left) := businessGrantOffsets x balance
    required+discretionary+left = balance ∧ discretionary ≤ x.otherStatePayablesCents := by
  simp only [businessGrantOffsets]; omega
def grantReferralRows (src : String) (x : BusinessRecovery) : Plan Effect :=
  let origin := originGrant src
  let authorized := activeGrantRecovery origin x
  let approved := grantRecovered origin x
  let taxable := approved.isSome
  let amount := approved.getD 0
  let provided := taxable && x.listProvidedToFTB && x.transmittingAgency == reportingOffice origin
  let net := businessGrantOffsets x (amount-x.previouslyCollectedCents)
  let competes := origin == .competes
  let small := origin == .smallBusiness
  let conflicting := match x.basis with | .approvedUnder18410_2 p => p.competingTaxCreditAwardForSameJobsOrInvestments | _ => false
  let definitions := directRow authorized "Apply these grant program definitions."
  let office := directRow authorized (if small then "CalOSBA is the Office of Small Business Advocate within GO-Biz."
    else "GO-Biz is the Governor's Office of Business and Economic Development.")
  let recovery := directRow taxable "Recommended recapture, to the extent approved by the designated authority." ++
    [clause taxable False (Effect.cents amount),
     clause (authorized && x.actuallyApprovedCents.isSome && !taxable) False
       (.review "Check the approving authority and the recommended and approved amounts.")]
  let referral := directRow taxable (if small then
    "CalOSBA must list each grantee and approved amount to FTB." else
    "GO-Biz must list each grantee and approved amount to FTB.") ++
    [clause (taxable && !provided) False (.review "Verify receipt of the correct agency's recapture list."),
     clause (competes && conflicting) False (.review "Check the same-project credit exclusion and the committee decision.")]
  let collection := [
    referral,
    directRow taxable "Recapture is final and payable to California. Credit overpayments under Parts 10, 10.2 and 11." ++
      [clause taxable False (.cents net.1)] ++
      directRow provided "FTB must collect by delinquent personal income tax mechanisms, including earnings withholding.",
    directRow taxable "Controller may offset state payables. Offset elected and remaining principal follow." ++
      [clause taxable False (.cents net.2.1),clause taxable False (.cents net.2.2),
       clause (taxable && amount < x.previouslyCollectedCents) False (.review "Check collections above the approved recapture.")],
    incorporatedParts provided,referralInterestRow provided x.interest,referredAgencyPowers provided,
    preserveTaxMission,separateFromIncome provided]
  ⟨src,if src == "19296" then [definitions,
    directRow authorized "California Competes grants under Government Code section 12096.6 et seq.",
    directRow authorized "Committee established by section 18410.2.",office,
    directRow authorized "Applicant meets the Government Code section 12096.6.1(b) criteria." ++
      [clause conflicting False (.review "Check the same-project credit restriction.")],recovery]
    else (if competes then [] else [definitions] ++
      (if small then [] else [directRow authorized "California Small Business and Nonprofit COVID-19 Supplemental Paid Sick Leave Relief Grant Program."]) ++
      [office,recovery]) ++ collection⟩
def grantProgramCase (src : String) : BusinessRecovery :=
  let s := originGrant src
  let basis := if s == .smallBusiness then BusinessGrantBasis.approvedUnder12100_82_5 else
    if s == .sickLeave then .approvedUnder12100_97 else .approvedUnder18410_2 ⟨500,0,36,false,false⟩
  ⟨⟨2025,8,1⟩,basis,approvalOffice s,750000,some 250000,reportingOffice s,true,0,120000,150000,100000,interestReferralCase⟩
theorem grant_authority_and_partial_approval :
    let g := grantProgramCase "19297"
    let h := grantProgramCase "19294"
    grantRecovered .competes g = some 250000 ∧
    grantRecovered .competes {g with approvingAuthority := .goBiz} = none ∧
    grantRecovered .smallBusiness {h with day := ⟨2030,12,1⟩} = none ∧
    grantRecovered .competes {g with day := ⟨2030,12,1⟩} = some 250000 ∧
    eligibleCompetesProject ⟨0,10000000,60,false,false⟩ ∧ !eligibleCompetesProject ⟨499,10000000,61,false,false⟩ := by decide +kernel
structure RecaptureAdministration where
  byFTBOrGOBiz : Bool
  necessaryOrAppropriate : Bool
  issuedUnderArticle : Bool
  informationObtainedForCompetes : Bool
  counterpartFTBOrGOBiz : Bool
  facilitatesRecovery : Bool
  separateArticleException : Bool
  deriving Repr, ToJson, FromJson
def interagencyGrantSharing (x : RecaptureAdministration) :=
  x.byFTBOrGOBiz && x.counterpartFTBOrGOBiz && x.facilitatesRecovery
def grantAgencyRows (src : String) (x : RecaptureAdministration) : Plan Effect :=
  ⟨src,[directRow (x.byFTBOrGOBiz && x.necessaryOrAppropriate) "May prescribe implementing regulations.",
    directRow (x.byFTBOrGOBiz && x.issuedUnderArticle) "Program guidance is outside the administrative rulemaking chapter.",
    directRow (x.byFTBOrGOBiz && x.informationObtainedForCompetes && !x.separateArticleException &&
      !interagencyGrantSharing x) "Apply section 19542 confidentiality.",
    directRow (interagencyGrantSharing x) "FTB and GO-Biz may exchange information for this recovery."]⟩
theorem competes_program_sharing (x : RecaptureAdministration) (h : interagencyGrantSharing x) :
    x.facilitatesRecovery ∧ x.counterpartFTBOrGOBiz := by simp [interagencyGrantSharing] at h; grind
end TaxLaw.StateProcedureLaw
