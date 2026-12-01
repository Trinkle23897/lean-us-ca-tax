import TaxLaw.ReviewNavigation

namespace TaxLaw.CollectionEvidence
open Lean CodeConstructionLaw ReviewEvidence

inductive Delegation where
  | planRecords | returnConfidentiality | estateInstallments | miningBasis
  deriving DecidableEq, Repr, ToJson, FromJson

structure Regulation where
  necessaryForSection : Bool
  socialSecurityConsulted : Bool
  deriving Repr, ToJson, FromJson

def prescribe (s : Delegation) (x : Regulation) : List (Norm Effect) :=
  let what : Effect := match s with
    | .planRecords => .right "Treasury may prescribe §6057 regulations."
    | .returnConfidentiality => .right "Treasury may prescribe §6103(q) regulations."
    | .estateInstallments => .duty "Treasury shall prescribe §6166 regulations."
    | .miningBasis => .duty "Treasury shall prescribe basis adjustments reflecting §617(d)(1) gain."
  [clause x.necessaryForSection (s = .planRecords ∧ !x.socialSecurityConsulted) what]

theorem consultation_required (s : Delegation) (x : Regulation) :
    (prescribe s x).map judge = [.excepted] ↔
      x.necessaryForSection ∧ s = .planRecords ∧ !x.socialSecurityConsulted := by
  simp [prescribe, judge, clause]
  split <;> simp_all

structure Disclosure where
  courtWouldCompelOrRestrainPublicDisclosure : Bool
  writtenDeterminationOrBackgroundFile : Bool
  title26Overrides : Bool
  discoveryOrderInJudicialProceeding : Bool
  deriving Repr, ToJson, FromJson

def disclosure (x : Disclosure) : List (Norm Effect) :=
  [clause (x.courtWouldCompelOrRestrainPublicDisclosure && x.writtenDeterminationOrBackgroundFile)
    (x.title26Overrides || x.discoveryOrderInJudicialProceeding)
    (.barred "Compulsory court direction of Treasury under §6110(m).")]

theorem discovery_saves (t : Bool) :
    (disclosure ⟨true,true,t,true⟩).map judge = [.excepted] := by
  simp [disclosure, judge, clause]

structure Termination where
  agreement6159Terminated : Bool
  taxpayerRequests : Bool
  deriving Repr, ToJson, FromJson

def termination (x : Termination) : List (Norm Effect) :=
  [clause True False (.duty "Establish independent administrative review procedures."),
   clause (x.agreement6159Terminated && x.taxpayerRequests) False
     (.right "Independent administrative review of this termination.")]

theorem review_on_request (x : Termination) :
    ((termination x).map judge)[1]? =
      some (.enacted (.right "Independent administrative review of this termination.")) ↔
      x.agreement6159Terminated ∧ x.taxpayerRequests := by
  cases x with
  | mk t r => cases t <;> cases r <;> decide +kernel

/-- Disjoint interest amounts already computed under §6601. The cutoff
    for the special demand is the last installment date before assessment. -/
structure Interest where
  section6167Extension : Bool
  annualInterestOnUnpaidExtendedTaxCents : Nat
  installmentElectionAndRecoveryDeficiencyAssessed : Bool
  negligenceIntentionalDisregardOrFraud : Bool
  allocatedToInstallmentNotYetDue : Bool
  deficiencyInterestBeforeCutoffCents : Nat
  deriving Repr, ToJson, FromJson

def interest (x : Interest) : List (Norm Effect) :=
  [clause x.section6167Extension False
     (.units "cents annually with the tax installment" x.annualInterestOnUnpaidExtendedTaxCents),
   clause (x.section6167Extension && x.installmentElectionAndRecoveryDeficiencyAssessed &&
           x.allocatedToInstallmentNotYetDue)
     x.negligenceIntentionalDisregardOrFraud
     (.units "cents payable on notice and demand" x.deficiencyInterestBeforeCutoffCents)]

theorem deficiency_exception (a b : Nat) :
    (interest ⟨true,a,true,true,true,b⟩).map judge =
      [.enacted (.units "cents annually with the tax installment" a), .excepted] := rfl

inductive Forum where
  | federalCourtReview | secretaryReview | refundAction
  | individualAgainstStateInStateForum | againstPayeeAgencyOrState
  | otherwiseAvailableAgainstSSA204 | other
  deriving DecidableEq, Repr, ToJson, FromJson

def forum (support6305 : Bool) (x : Bool × Forum) : List (Norm Effect) :=
  let (authorized, action) := x
  [clause (authorized && (action == .federalCourtReview || action == .secretaryReview)) False
     (.barred "Review of collection under §6305(a) or of reduction under §6402(c)–(f)."),
   clause (authorized && !support6305 && action == .refundAction) False
     (.finding "Action against US for recovery is a tax refund suit" false),
   clause (authorized && (if support6305 then action == .individualAgainstStateInStateForum
            else action == .againstPayeeAgencyOrState || action == .otherwiseAvailableAgainstSSA204))
     False (.finding "Action precluded by this subsection" false)]

theorem review_forums :
    ((forum true (true, .individualAgainstStateInStateForum)).map judge)[2]? =
        some (.enacted (.finding "Action precluded by this subsection" false)) ∧
    ((forum false (true, .refundAction)).map judge)[1]? =
        some (.enacted (.finding "Action against US for recovery is a tax refund suit" false)) :=
  by decide +kernel

structure FiscalTotals where
  accountReceiptsCents : Nat
  administrativeCostsCents : Nat
  programCostsCents : Nat
  compliancePersonnelHired : Nat
  compliancePersonnelEmployed : Nat
  collectedRevenueCents : Nat
  deriving Repr, ToJson, FromJson

structure AnnualReport where
  fiscalYear : Nat
  previousActual : Option FiscalTotals
  currentActual : Option FiscalTotals
  currentEstimated : Option FiscalTotals
  followingEstimated : Option FiscalTotals
  toAllFourCommittees : Bool
  submitted : California.Date
  deriving Repr, ToJson, FromJson

def report (x : AnnualReport) : List (Norm Effect) :=
  let onTime := x.submitted.valid && x.submitted.year == x.fiscalYear && x.submitted.month ≤ 3
  [clause True False (.duty "Commissioner reports to Senate Finance and Appropriations and House Ways and Means and Appropriations by March."),
   clause True False (.finding "Timely submission covering all four committees and fiscal datasets"
      (onTime && x.toAllFourCommittees && x.previousActual.isSome && x.currentActual.isSome &&
        x.currentEstimated.isSome && x.followingEstimated.isSome))]

def annual : AnnualReport :=
  let totals := some (FiscalTotals.mk 3400 330 450 1 2 9200)
  ⟨2025,totals,totals,totals,totals,true,⟨2025,3,31⟩⟩

theorem current_and_next_estimates :
    (report annual).map judge ≠ (report {annual with followingEstimated := none}).map judge ∧
    (report annual).map judge ≠ (report {annual with currentEstimated := none}).map judge :=
  by decide +kernel

def jointHearing (bothHearingsAndPracticability : Bool × Bool) : List (Norm Effect) :=
  [clause bothHearingsAndPracticability.1 (!bothHearingsAndPracticability.2)
    (.duty "Conduct the §6320 hearing in conjunction with §6330.")]

theorem impracticable :
    (jointHearing (true,false)).map judge = [.excepted] := rfl

structure Issue where
  relevant : Bool
  contestsUnderlyingLiability : Bool
  deficiencyNoticeInTimeToPetition : Bool
  otherPriorOpportunity : Bool
  raisedAndConsideredBefore : Bool
  meaningfulParticipation : Bool
  frivolousOrDelay6702 : Bool
  finalPartnershipDetermination : Bool
  laterHearingRemediesExhaustedAndAffectingChange : Bool
  considered : Bool
  deriving Repr, ToJson, FromJson

def admissible (i : Issue) : Bool :=
  let precluded := (i.raisedAndConsideredBefore && i.meaningfulParticipation) ||
    i.frivolousOrDelay6702 || i.finalPartnershipDetermination
  i.relevant && !(i.contestsUnderlyingLiability &&
    (i.deficiencyNoticeInTimeToPetition || i.otherPriorOpportunity)) &&
    (!precluded || i.laterHearingRemediesExhaustedAndAffectingChange)

structure Hearing where
  conducted6330 : Bool
  verificationObtainedAndConsidered : Bool
  issuesRaised : List Issue
  efficiencyAndIntrusionWeighed : Bool
  deriving Repr, ToJson, FromJson

def determination (x : Hearing) : List (Norm Effect) :=
  let considered := x.issuesRaised.all fun i => !admissible i || i.considered
  [clause x.conducted6330 False (.duty "Obtain and consider verification, consider permissible issues raised, and weigh efficiency against unnecessary intrusion."),
   clause x.conducted6330 False (.finding "All three §6330(c)(3) considerations addressed"
      (x.verificationObtainedAndConsidered && considered && x.efficiencyAndIntrusionWeighed))] ++
    x.issuesRaised.map fun i => clause x.conducted6330 (!admissible i)
      (.finding "Permissible issue considered" i.considered)

def alternative : Issue := ⟨true,false,true,false,false,false,false,false,false,true⟩

theorem issue_and_opportunity :
    admissible alternative ∧
    !admissible {alternative with contestsUnderlyingLiability := true} ∧
    !admissible {alternative with raisedAndConsideredBefore := true, meaningfulParticipation := true} ∧
    admissible {alternative with
      raisedAndConsideredBefore := true, meaningfulParticipation := true,
      laterHearingRemediesExhaustedAndAffectingChange := true} := by decide +kernel

/-- The §6344(a)(1) and (2) lists have different destinations. -/
inductive Levy where
  | incomeEstateGiftOr41Through44 | employmentOrMiscExcise | other
  deriving DecidableEq, Repr, ToJson, FromJson

def levy (x : Levy) : List (Norm Effect) :=
  [clause (x ≠ .other) False (.reference "US:6502/a"),
   clause (x = .incomeEstateGiftOr41Through44) False (.reference "US:6503/a/1")]

theorem levy_destinations :
    (levy .employmentOrMiscExcise).map judge = [.enacted (.reference "US:6502/a"),.unmet] ∧
    (levy .incomeEstateGiftOr41Through44).map judge =
      [.enacted (.reference "US:6502/a"),.enacted (.reference "US:6503/a/1")] := by decide +kernel

end TaxLaw.CollectionEvidence
