import TaxLaw.EmployeeProtectionInTrust
import TaxLaw.EmployeeElectionsAndAppreciation

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California

/-- Measure the eligible stock class and prior elections at a common value.
    Take the ESOP-specific or public securities branch for the same holdings. -/
structure EmployerSecuritiesElection where
  esop : Bool := false
  taxCredit409a : Bool := false
  listed : Bool := false
  listedGroup : Bool := false
  parentOrEmployerPublic : Bool := false
  specialTrackedClass : Bool := false
  separateWithoutKM : Bool := false
  oneParticipant : Bool := false
  planYearEnd : Date := ⟨2025,12,31⟩
  planYear : Nat := 2025
  firstQualifiedPlanYear : Nat := 2025
  age : Nat := 0
  yearsOfParticipation : Nat := 0
  legacyElection : Bool := false
  totalEligibleBaseWithPreviousElections : Nat := 0
  earlierDiversified : Nat := 0
  alternatives : Nat := 0
  serviceYears : Nat := 0
  beneficiary : Bool := false
  participantDeceased : Bool := false
  employeeValue : Nat := 0
  pre2007EmployerValue : Nat := 0
  laterEmployerValue : Nat := 0
  age55ThreeYearsAt2006 : Bool := false
  yearsSinceFirstApplication : Nat := 18
  deriving Repr, ToJson, FromJson

def publicSecurityMandate (s : EmployerSecuritiesElection) :=
  !s.oneParticipant && !(s.esop && s.separateWithoutKM) &&
    (s.listed || (s.listedGroup && (s.parentOrEmployerPublic || s.specialTrackedClass)))

def electionStart401 (s : EmployerSecuritiesElection) :=
  if s.firstQualifiedPlanYear == 1987 && s.legacyElection then 1988
  else max s.firstQualifiedPlanYear 1987

def esopQualifiedElector (s : EmployerSecuritiesElection) :=
  (s.esop || s.taxCredit409a) && s.age ≥ 55 && s.yearsOfParticipation ≥ 10

def privateElectionApplies (s : EmployerSecuritiesElection) :=
  let y := electionStart401 s
  !publicSecurityMandate s && esopQualifiedElector s && y ≤ s.planYear && s.planYear < y+6

def privateEsopNumerator (s : EmployerSecuritiesElection) :=
  let factor := if s.planYear == electionStart401 s + 5 then 2 else 1
  if privateElectionApplies s then factor*s.totalEligibleBaseWithPreviousElections-4*s.earlierDiversified else 0

def oldStockPercent (s : EmployerSecuritiesElection) :=
  if s.age55ThreeYearsAt2006 || s.yearsSinceFirstApplication ≥ 2 then 100
  else 33*(s.yearsSinceFirstApplication+1)

def diversifiableHundredths (s : EmployerSecuritiesElection) :=
  s.pre2007EmployerValue * oldStockPercent s + s.laterEmployerValue * 100

structure PlanPaymentRoute where
  singleNonCSEC412 : Bool := false
  sameEmployerDeferrals : DeferralsAcrossEmployers := {}
  mandatoryCashout : Bool := false
  cashoutPresentValue411 : Nat := 0
  rolloverEligible : Nat := 0
  pretax : Nat := 0
  electDirect : Bool := false
  otherEligibleDestination : Bool := false
  separateDCTrust : Bool := false
  toIndividual : Bool := false
  electCash : Bool := false
  liquidityShort : Bool := false
  annuityStartsDuringShortfall : Bool := false
  proposedPayment : Nat := 0
  singleWithSupplement : Nat := 0
  covered4021SingleNonCSEC : Bool := false
  bankruptcyIncreaseBeforeReorganization : Bool := false
  postAmendmentAttainmentBP : Nat := 0
  deMinimisAndReasonableApproved : Bool := false
  onlyRepeals412d2 : Bool := false
  requiredToQualify : Bool := false
  deriving Repr, ToJson, FromJson

def amountOfDirectRight (b : PlanPaymentRoute) :=
  if b.toIndividual || b.separateDCTrust then b.rolloverEligible
  else if b.otherEligibleDestination then min b.rolloverEligible b.pretax else 0

def automaticTransfer401 (b : PlanPaymentRoute) :=
  b.mandatoryCashout && b.cashoutPresentValue411 ≤ 7000 && b.rolloverEligible > 1000 &&
    !b.electDirect && !b.electCash

def barDebtorAmendment (b : PlanPaymentRoute) :=
  b.covered4021SingleNonCSEC && b.bankruptcyIncreaseBeforeReorganization &&
    b.postAmendmentAttainmentBP < 10000 && !b.deMinimisAndReasonableApproved &&
    !b.onlyRepeals412d2 && !b.requiredToQualify

def electionsAndPayments401 (x : EmployeeFundTrust) (s : EmployerSecuritiesElection) (b : PlanPaymentRoute) : List Finding :=
  let rule := instructionIf true
  let esop := !x.db && (s.esop || s.taxCredit409a)
  let qualified := esop && esopQualifiedElector s
  let pub := !x.db && publicSecurityMandate s
  let privateElection := esop && privateElectionApplies s
  let destination := b.toIndividual || b.separateDCTrust || b.otherEligibleDestination
  let directed := b.electDirect && destination
  let defaultIRA := automaticTransfer401 b
  let debtor := b.covered4021SingleNonCSEC && b.bankruptcyIncreaseBeforeReorganization
  let employer := pub && (s.serviceYears ≥ 3 || (s.beneficiary && s.participantDeceased))
  let specialEsop := s.esop && s.separateWithoutKM
  let noLook := !s.listed && !s.parentOrEmployerPublic && !s.specialTrackedClass
  [instructionIf esop "Require diversification and independent valuation.",
   shareIf privateElection (privateEsopNumerator s) 4 ++ dateIf privateElection (Statute.plusDays 90 s.planYearEnd),
   instructionIf privateElection "Implement within ninety days after election period.",
   dateIf privateElection (Statute.plusDays 180 s.planYearEnd),
   instructionIf privateElection "Alternative of three options and timely actual investment.",
   instructionIf qualified "Both age 55 and ten participation years.",
   countIf privateElection 6,
   countIf qualified s.firstQualifiedPlanYear,
   countIf qualified (max s.firstQualifiedPlanYear 1987),
   countIf (s.legacyElection && s.firstQualifiedPlanYear == 1987) 1988,
   instructionIf pub "Subsection (35) supersedes election formula.",
   instructionIf (esop && !s.listed) "Independent §170(a)(1)-type appraiser required for all plan valuations.",
   instructionIf (x.db && b.singleNonCSEC412) "Require §436 restrictions.",
   amountIf true (deferralExcess b.sameEmployerDeferrals),
   instructionIf directed "Provide direct rollover.",
   instructionIf b.electDirect "Distributee elects direct payment.",
   instructionIf destination "Eligible destination designated.",
   amountIf directed (amountOfDirectRight b),
   instructionIf defaultIRA "Mandatory automatic rollover.",
   amountIf defaultIRA b.rolloverEligible,
   instructionIf defaultIRA "No affirmative direct or cash election.",
   amountIf defaultIRA b.rolloverEligible ++ instructionIf defaultIRA "Administrator chooses IRA. Written notice permits later change of IRA.",
   amountIf b.mandatoryCashout 7000,
   amountIf directed (min b.rolloverEligible b.pretax),
   instructionIf (directed && b.separateDCTrust) "Separate taxable and other amounts in receiving defined contribution trust.",
   instructionIf (b.toIndividual || defaultIRA) "IRA or individual retirement annuity can receive nontaxable portion.",
   rule "Use §402(c)(4) rollover definition.",
   rule "Use §402(c)(8)(B) receiving plans.",
   instructionIf b.liquidityShort "Allow pausing specified payments.",
   instructionIf b.liquidityShort "Apply only during qualifying liquidity underpayment.",
   amountIf (b.liquidityShort && b.annuityStartsDuringShortfall) (b.proposedPayment - b.singleWithSupplement),
   instructionIf b.liquidityShort "Pause irrevocable insurer purchase.",
   instructionIf b.liquidityShort "Include regulatory payments.",
   instructionIf b.liquidityShort "Underpayment from §430(j)(4)(A) or §433(f)(5) shortfall.",
   instructionIf (barDebtorAmendment b) "Liability increase defeats qualification.",
   instructionIf debtor "Include benefit increase.",
   instructionIf debtor "Include changed accrual.",
   instructionIf debtor "Include changed nonforfeitability.",
   instructionIf debtor "Debtor employee amendment before reorganization becomes effective.",
   instructionIf debtor "Apply funding and limited amendment exceptions.",
   ratioIf debtor b.postAmendmentAttainmentBP 10000,
   instructionIf (debtor && b.deMinimisAndReasonableApproved) "Approved small increase.",
   instructionIf (debtor && b.onlyRepeals412d2) "Pure repeal.",
   instructionIf (debtor && b.requiredToQualify) "Necessary for qualification.",
   instructionIf b.covered4021SingleNonCSEC "Within ERISA §4021.",
   instructionIf debtor "Use §412(b)(1) employer excluding paragraph (2).",
   instructionIf true "Permit Title IV missing participant transfers to PBGC at termination.",
   instructionIf pub "Require public employer security divestiture rights.",
   amountIf pub s.employeeValue,
   shareIf employer (diversifiableHundredths s) 100,
   instructionIf (employer && s.serviceYears ≥ 3) "Three service years completed.",
   instructionIf (employer && s.beneficiary) "Covers beneficiary of qualifying or deceased participant.",
   instructionIf employer "Direct sale and equivalent reinvestment.",
   instructionIf (pub && s.alternatives < 3) "Fails three diversified materially different nonemployer risk and return options.",
   instructionIf pub "Reasonable opportunities at least quarterly suffice.",
   instructionIf pub "Bar unique restrictions except applicable securities law or regulatory exception.",
   rule "Apply plan scope before imposing the public security rule.",
   instructionIf pub "Contribution plan holding public or deemed public employer stock.",
   instructionIf specialEsop "Except separate employee stock ownership plan.",
   instructionIf specialEsop "Exclude §401(k),(m) monies and earnings from separate plan.",
   instructionIf specialEsop "Separate §414(l) plan.",
   instructionIf s.oneParticipant "Owner-only plan excluded.",
   rule "Use first day of plan year.",
   rule "Include sole 100 percent owner alone or with spouse.",
   rule "Include sponsor partners alone or with spouses.",
   instructionIf (s.listedGroup && !s.listed) "Public stock elsewhere in controlled group generally counts.",
   instructionIf noLook "Exception requires both conditions.",
   instructionIf noLook "Neither employer nor parent issued listed stock.",
   instructionIf noLook "Neither issued special class tracking listed group member risks or rights.",
   rule "Define corporations for deemed public stock.",
   rule "Substitute 50 percent throughout §1563(a).",
   rule "Employer corporation maintains plan.",
   rule "Parent defined by §424(e).",
   rule "Apply statutory plan definitions.",
   rule "Protect applicable individual.",
   instructionIf (!s.beneficiary) "Participant.",
   instructionIf s.beneficiary "Beneficiary with rights in account.",
   rule "Deferral under §402(g)(3)(A).",
   rule "Security under ERISA §407(d)(1).",
   rule "ESOP under §4975(e)(7).",
   rule "Public means readily tradable on established securities market.",
   rule "Use §411(a)(5) service.",
   shareIf employer (s.pre2007EmployerValue * oldStockPercent s) 100,
   instructionIf (employer && s.age55ThreeYearsAt2006) "Full rights despite legacy phase-in.",
   ratioIf employer (oldStockPercent s) 100]

def privateEmployerStock (since : Nat) : EmployerSecuritiesElection :=
  { esop := true, age := 60, yearsOfParticipation := 15, firstQualifiedPlanYear := 2025-since,
    totalEligibleBaseWithPreviousElections := 40000, earlierDiversified := 10000 }

theorem last_esop_right_doubles_target_only_in_year_six :
    privateEsopNumerator (privateEmployerStock 4) = 0 ∧
    privateEsopNumerator (privateEmployerStock 5) / 4 = 10000 ∧
    privateEsopNumerator (privateEmployerStock 6) = 0 ∧
    privateEsopNumerator { privateEmployerStock 5 with listed := true } = 0 := by decide +kernel

def silentFormerWorker (v : Nat) : PlanPaymentRoute :=
  { mandatoryCashout := true, cashoutPresentValue411 := v, rolloverEligible := v, pretax := v }

theorem default_rollover_is_above_one_thousand_through_seven_thousand :
    automaticTransfer401 (silentFormerWorker 1000) = false ∧
    automaticTransfer401 (silentFormerWorker 1001) = true ∧
    automaticTransfer401 (silentFormerWorker 7000) = true ∧
    automaticTransfer401 (silentFormerWorker 7001) = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
