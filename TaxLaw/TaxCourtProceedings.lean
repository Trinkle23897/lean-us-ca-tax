import TaxLaw.MarketEntries
import TaxLaw.CourtProceeding
import TaxLaw.ProduceEvidence
import TaxLaw.FiniteTaxReference

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive CourtRole where
  | judge | special | clerk | deputy | lawClerk | staff | writtenDelegate | consultant | outsider
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ContemptType where
  | none | vicinity | officer | disobedience
  deriving Repr, DecidableEq, ToJson, FromJson

inductive CourtAct where
  | determine | declaratory | dismiss | jurisdiction | timeBar
  deriving Repr, DecidableEq, ToJson, FromJson

inductive EmploymentGrievance where
  | grade | adverse | merit | counsel | equality
  deriving Repr, DecidableEq, ToJson, FromJson
structure CourtFeeRequest where
  authorizedParticipant : Bool
  judgeOrSpecial : Bool
  fixedAmount : Nat
  annualPrior : Nat
  deriving Repr, ToJson, FromJson

structure ClosedLocation where
  due : California.Date
  first : California.Date
  last : California.Date
  clerk : Bool
  portal : Bool
  fee : Nat
  deriving Repr, ToJson, FromJson

structure ProofIssue where
  fraudIntent : Bool
  knowingManagerIssue : Bool
  transferee : Bool
  managerProvision : Nat
  deriving Repr, ToJson, FromJson

structure WitnessProcess where
  officer : CourtRole
  authorizedOrder : Bool
  foreignPetitionerMotionAndCause : Bool
  inabilityShown : Bool
  reason : ContemptType
  deriving Repr, ToJson, FromJson

structure WitnessFees where
  summonedOrDeposition : Bool
  forSecretary : Bool
  fees : Nat
  mileage : Nat
  expenses : Nat
  deriving Repr, ToJson, FromJson

structure HearingRecord where
  act : CourtAct
  entry : California.Date
  divisionReport : California.Date
  determined : Option Nat
  chiefDirectedTimelyReview : Bool
  confidential : Bool
  finalOrder : Bool
  entitledMotion : Bool
  deriving Repr, ToJson, FromJson

structure JudgeHearing where
  taxJudgeOrSpecial : Bool
  properProcedure : Bool
  causeForRemoval : Bool
  fees1821 : Nat
  allowed361 : Nat
  deriving Repr, ToJson, FromJson

structure EmployeeRights where
  office : CourtRole
  priorAndContinuing : Bool
  serviceNonTemporary : Bool
  appointmentQualified : Bool
  preferenceEligible : Bool
  fullServiceMonths : Nat
  necessaryTravel : Nat
  carriedLeave : Nat
  saved : List EmploymentGrievance
  deriving Repr, ToJson, FromJson

def filingDelay (x : ClosedLocation) :=
  Proceedings.tollDays (civilDay x.last+1-civilDay x.first)
    ((x.clerk || x.portal) && x.first.stamp ≤ x.due.stamp && x.due.stamp ≤ x.last.stamp)
def knowledgeBurden (x : ProofIssue) :=
  x.knowingManagerIssue && [4941,4944,4945,4951,4952,4955,4912,4958].contains x.managerProvision
def judicialOfficer (x : CourtRole) := x == .judge || x == .special
def secretaryOrParty (x : WitnessFees) :=
  if x.summonedOrDeposition then x.fees+x.mileage+x.expenses else 0
def deficiencyRecord (x : HearingRecord) :=
  match x.act with
  | .timeBar => some 0
  | .determine | .dismiss => x.determined
  | _ => none
def savedAppeals (x : EmployeeRights) := if x.priorAndContinuing then x.saved else []
def competitiveStatus (x : EmployeeRights) :=
  x.serviceNonTemporary && x.appointmentQualified && x.fullServiceMonths ≥ 12
inductive TrialResponse where
  | ref (source : String)
  | filing (charge : Nat) (due : California.Date)
  | proofIRS (specific : Bool)
  | oath (administer subpoena foreignProduce makeAvailable contempt : Bool)
  | witness (dollars : Nat) (irsPaysMayAdvance : Bool)
  | deficiency (rendered : California.Date) (amount : Option Nat)
  | division (byDay : Option California.Date)
  | record (publicAccess mayWithdraw : Bool)
  | small (result : Option Proceedings.ProcedureResult)
  | complaint (jurisdiction cause : Bool) (allowances : Nat)
  | fee (dollars : Nat) (purpose : String)
  | staff (saved : List EmploymentGrievance) (competitive preference : Bool) (travel leaveDays : Nat)
  | evidence (burden : Option TraderRights.Burden)
  deriving Repr, DecidableEq, ToJson
def blockedFiling : ClosedLocation := ⟨⟨2025,10,4⟩,⟨2025,10,2⟩,⟨2025,10,6⟩,false,true,75⟩
def enteredJudgment : HearingRecord := ⟨.dismiss,⟨2025,6,1⟩,⟨2025,4,25⟩,some 30000,false,true,true,true⟩
def chargedAnnual (x : CourtFeeRequest) :=
  if x.authorizedParticipant then min x.fixedAmount (30-x.annualPrior) else 0

def petitionOfficeValue (x : ClosedLocation) : TrialResponse :=
  .filing (min 60 x.fee) (California.Statute.plusDays (filingDelay x) x.due)

def fraudPetitionProofValue (x : ProofIssue) : TrialResponse :=
  .proofIRS (x.fraudIntent || knowledgeBurden x || x.transferee)

def witnessTestimonyValue (x : WitnessProcess) : TrialResponse :=
  let judge := judicialOfficer x.officer
  .oath (judge || [CourtRole.clerk,.deputy,.writtenDelegate].contains x.officer)
    (judge && x.authorizedOrder) (x.foreignPetitionerMotionAndCause && !x.inabilityShown)
    (x.foreignPetitionerMotionAndCause && x.inabilityShown) (x.reason != .none)

def witnessPaymentValue (x : WitnessFees) : TrialResponse :=
  .witness (secretaryOrParty x) (x.forSecretary && x.summonedOrDeposition)

def deficiencyRecordOrderValue (x : HearingRecord) : TrialResponse :=
  .deficiency x.entry (deficiencyRecord x)

def divisionReportReviewValue (x : HearingRecord) : TrialResponse :=
  .division (if x.chiefDirectedTimelyReview then none else some (California.Statute.plusDays 30 x.divisionReport))

def publicRecordOrderValue (x : HearingRecord) : TrialResponse :=
  .record (!x.confidential) (x.finalOrder && x.entitledMotion)

def smallProcedureValue (x : Proceedings.Trial) : TrialResponse :=
  .small (Proceedings.trialProcedure x).toOption

def transfereeEvidenceValue (x : Fin 2) : TrialResponse :=
  .ref (["6902(a)","6902(b)"][x.val]?.getD "")

def judicialInquiryValue (x : JudgeHearing) : TrialResponse :=
  let can := x.taxJudgeOrSpecial && x.properProcedure
  .complaint can (can && x.causeForRemoval) (if can then x.fees1821+x.allowed361 else 0)

def courtPersonnelValue (x : EmployeeRights) : TrialResponse :=
  .staff (savedAppeals x) (competitiveStatus x) x.preferenceEligible x.necessaryTravel
    (if x.office == .lawClerk then x.carriedLeave else 0)

def annualPracticeFeeValue (x : CourtFeeRequest) : TrialResponse :=
  .fee (chargedAnnual x) (Proceedings.allocation .practice)

def credibleProofValue (x : TraderRights.Disputed) : TrialResponse :=
  .evidence (TraderRights.examination x).toOption

def conferenceFeeValue (x : CourtFeeRequest) : TrialResponse :=
  .fee (if x.authorizedParticipant && !x.judgeOrSpecial then x.fixedAmount else 0)
    (Proceedings.allocation .conference)


theorem filing_inaccessible_inclusive :
    filingDelay blockedFiling = 19 ∧
    filingDelay {blockedFiling with due := ⟨2025,10,7⟩} = 0 := by decide +kernel
theorem annual_limit_accounts_for_prior :
    chargedAnnual ⟨true,false,20,12⟩ = 18 := by decide +kernel

def petitionOfficeRows (x : ClosedLocation) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val true (min 60 x.fee)],
   [countIf true (filingDelay x), dateIf true (California.Statute.plusDays (filingDelay x) x.due)],
   [ok (x.clerk || x.portal)],
   [ok x.clerk],
   [ok x.portal]]

def fraudPetitionProofRows (x : ProofIssue) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"

  [[ok x.fraudIntent],
   [ok (knowledgeBurden x)],
   [checkIf x.transferee "§6902(a)"]]

def witnessTestimonyRows (x : WitnessProcess) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"

  [[ok (judicialOfficer x.officer || [CourtRole.clerk,.deputy,.writtenDelegate].contains x.officer)],
   [ok (judicialOfficer x.officer && x.authorizedOrder)],
   [ok (judicialOfficer x.officer && x.authorizedOrder)],
   [traceIf x.foreignPetitionerMotionAndCause "Produce or make available if unable. Permit inspection."],
   [ok (x.reason != .none)],
   [ok (x.reason == .vicinity)],
   [ok (x.reason == .officer)],
   [ok (x.reason == .disobedience)],
   [checkIf true "Access to enforcement assistance"]]

def witnessPaymentRows (x : WitnessFees) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val x.summonedOrDeposition (x.fees+x.mileage)],
   [val true (secretaryOrParty x)],
   [traceIf (x.summonedOrDeposition && x.forSecretary) "Secretary may advance"],
   [traceIf (x.summonedOrDeposition && !x.forSecretary) "Requesting party pays"]]

def deficiencyRecordOrderRows (x : HearingRecord) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[traceIf true "Prompt report, findings or opinion and decision"],
   [traceIf true "Prompt report, findings or opinion and decision"],
   [dateIf true x.entry],
   [val (x.act == .dismiss && x.determined.isSome) (x.determined.getD 0)],
   [val (x.act == .timeBar) 0],
   [ok (x.entry.stamp < 19260226)],
   [checkIf true "§6673"]]

def divisionReportReviewRows (x : HearingRecord) : TradeRows :=


  [[dateIf true x.divisionReport],
   [dateIf (!x.chiefDirectedTimelyReview) (California.Statute.plusDays 30 x.divisionReport)]]

def publicRecordOrderRows (x : HearingRecord) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"

  [[ok (!x.confidential)],
   [traceIf x.confidential "Protect confidential records"],
   [ok (x.finalOrder && x.entitledMotion)]]

def smallProcedureRows (x : Proceedings.Trial) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"
  let val (b : Bool) (n : Nat) := valueIf b n
  let z := Proceedings.choice x
  let kind (k : Proceedings.ClaimKind) := val (x.kind == k) z.comparedWith50000

  [[val true z.comparedWith50000],
   [kind .incomeYear],
   [kind .estate],
   [kind .giftYear],
   [kind .coveredExcisePeriodOrEvent],
   [ok z.proceedsUnderSmallCase],
   [ok z.statutoryOtherCourtReviewBarIfEnteredHere],
   [traceIf z.proceedsUnderSmallCase "Disputed amounts within limits plus concessions"],
   [ok z.mayDiscontinue],
   [val true ((x.units.map (·.coveredAdditions)).sum)],
   [ok (Proceedings.aggregate x.kind)],
   [kind .spouse],
   [kind .collection],
   [kind .abatement]]

def transfereeEvidenceRows (x : Fin 2) : TradeRows :=


  [[checkIf (x.val == 0) "6902(a)"],
   [checkIf (x.val == 1) "6902(b)"]]

def judicialInquiryRows (x : JudgeHearing) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n

  [[checkIf x.taxJudgeOrSpecial "Judicial council powers and procedures"],
   [checkIf x.causeForRemoval "§7443(f) and 28 USC §§354–360"],
   [val x.properProcedure x.fees1821],
   [val x.properProcedure x.allowed361]]

def courtPersonnelRows (x : EmployeeRights) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"
  let val (b : Bool) (n : Nat) := valueIf b n
  let saved (k : EmploymentGrievance) := ok ((savedAppeals x).contains k)

  List.flatten
    [[[traceIf (x.office == .clerk) "Serves at pleasure of Court"],
      [traceIf (x.office == .lawClerk) "Approved staff serve at pleasure of appointing judge"],
      [countIf (x.office == .lawClerk) x.carriedLeave],
      [ok (x.office == .staff)],
      [checkIf true "Comparable Article III compensation when feasible"],
      [traceIf true "May provide employee evaluation and incentive programs"]],
     List.replicate 3 [traceIf true "Prohibit discrimination and establish redress"],
     [[ok (x.office == .consultant)],
      [ok x.priorAndContinuing],
      [saved .grade],
      [saved .adverse],
      [saved .merit],
      [saved .counsel],
      [saved .equality],
      [countIf x.priorAndContinuing (savedAppeals x).length],
      [ok (competitiveStatus x)]],
     List.replicate 3 [checkIf true "5 USC §§2301(b), 2302(b)"],
     [[ok x.preferenceEligible],
      [val true x.necessaryTravel],
      [checkIf (judicialOfficer x.office) "§§7443, 7443A"]]]

def annualPracticeFeeRows (x : CourtFeeRequest) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val true (chargedAnnual x)],
   [traceIf x.authorizedParticipant (Proceedings.allocation .practice)]]

def credibleProofRows (x : TraderRights.Disputed) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"
  let z := TraderRights.whoBears x

  [[ok z.federalProofCredibleEvidence],
   [ok x.credibleEvidenceIntroduced],
   [ok x.substantiatedAndRecordsMaintained],
   [ok x.fullyCooperatedWithReasonableRequests],
   [ok (x.partnershipCorporationTrust && x.entityMeets7430SizeAndProceduralTests)],
   [ok x.qualifiedTrust645YearEndStrictlyBetweenDeathAndApplicableDate],
   [ok x.otherSpecificCodeBurden],
   [ok z.federalProofStatisticalReconstruction],
   [ok z.federalProductionForIndividualPenalty]]

def conferenceFeeRows (x : CourtFeeRequest) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n

  [[traceIf x.judgeOrSpecial "May summon for annual conference"],
   [val (x.authorizedParticipant && !x.judgeOrSpecial) x.fixedAmount]]

inductive TrialAndEvidenceQuestion where
  | petitionOffice (facts : ClosedLocation)
  | fraudPetitionProof (facts : ProofIssue)
  | witnessTestimony (facts : WitnessProcess)
  | witnessPayment (facts : WitnessFees)
  | deficiencyRecordOrder (facts : HearingRecord)
  | divisionReportReview (facts : HearingRecord)
  | publicRecordOrder (facts : HearingRecord)
  | smallProcedure (facts : Proceedings.Trial)
  | transfereeEvidence (facts : Fin 2)
  | judicialInquiry (facts : JudgeHearing)
  | courtPersonnel (facts : EmployeeRights)
  | annualPracticeFee (facts : CourtFeeRequest)
  | credibleProof (facts : TraderRights.Disputed)
  | conferenceFee (facts : CourtFeeRequest)
  deriving Repr, ToJson, FromJson

def trialAndEvidencePlan : TrialAndEvidenceQuestion → Plan TradeEffect
  | .petitionOffice x => ⟨"US:7451",petitionOfficeRows x⟩
  | .fraudPetitionProof x => ⟨"US:7454",fraudPetitionProofRows x⟩
  | .witnessTestimony x => ⟨"US:7456",witnessTestimonyRows x⟩
  | .witnessPayment x => ⟨"US:7457",witnessPaymentRows x⟩
  | .deficiencyRecordOrder x => ⟨"US:7459",deficiencyRecordOrderRows x⟩
  | .divisionReportReview x => ⟨"US:7460",divisionReportReviewRows x⟩
  | .publicRecordOrder x => ⟨"US:7461",publicRecordOrderRows x⟩
  | .smallProcedure x => ⟨"US:7463",smallProcedureRows x⟩
  | .transfereeEvidence x => ⟨"US:7465",transfereeEvidenceRows x⟩
  | .judicialInquiry x => ⟨"US:7466",judicialInquiryRows x⟩
  | .courtPersonnel x => ⟨"US:7471",courtPersonnelRows x⟩
  | .annualPracticeFee x => ⟨"US:7475",annualPracticeFeeRows x⟩
  | .credibleProof x => ⟨"US:7491",credibleProofRows x⟩
  | .conferenceFee x => ⟨"US:7470A",conferenceFeeRows x⟩

abbrev trialAndEvidenceRule := readPlan trialAndEvidencePlan
theorem trialAndEvidence_cases (k : String) (x : TrialAndEvidenceQuestion) (v : Judgments TradeEffect) :
    resolve (trialAndEvidenceRule k) x = some v ↔ permits (trialAndEvidenceRule k) x v :=
  prescribed_effect _ _ _

def trialAndEvidenceAnswer (x : TrialAndEvidenceQuestion) :=
  some (match x with
    | .petitionOffice q => petitionOfficeValue q
    | .fraudPetitionProof q => fraudPetitionProofValue q
    | .witnessTestimony q => witnessTestimonyValue q
    | .witnessPayment q => witnessPaymentValue q
    | .deficiencyRecordOrder q => deficiencyRecordOrderValue q
    | .divisionReportReview q => divisionReportReviewValue q
    | .publicRecordOrder q => publicRecordOrderValue q
    | .smallProcedure q => smallProcedureValue q
    | .transfereeEvidence q => transfereeEvidenceValue q
    | .judicialInquiry q => judicialInquiryValue q
    | .courtPersonnel q => courtPersonnelValue q
    | .annualPracticeFee q => annualPracticeFeeValue q
    | .credibleProof q => credibleProofValue q
    | .conferenceFee q => conferenceFeeValue q)

def trialAndEvidenceCalcRule (k : String) (x : TrialAndEvidenceQuestion) : Option (Resolution TrialResponse) := do
  let ok : Bool := match x with
    | .petitionOffice _ => k == "US:7451"
    | .fraudPetitionProof _ => k == "US:7454"
    | .witnessTestimony _ => k == "US:7456"
    | .witnessPayment _ => k == "US:7457"
    | .deficiencyRecordOrder _ => k == "US:7459"
    | .divisionReportReview _ => k == "US:7460"
    | .publicRecordOrder _ => k == "US:7461"
    | .smallProcedure _ => k == "US:7463"
    | .transfereeEvidence _ => k == "US:7465"
    | .judicialInquiry _ => k == "US:7466"
    | .courtPersonnel _ => k == "US:7471"
    | .annualPracticeFee _ => k == "US:7475"
    | .credibleProof _ => k == "US:7491"
    | .conferenceFee _ => k == "US:7470A"
  guard ok
  let r ← trialAndEvidenceAnswer x
  return .onlyWhen true r r

theorem trialAndEvidenceCalc_exact (k : String) (x : TrialAndEvidenceQuestion) (r : TrialResponse) :
    resolve (trialAndEvidenceCalcRule k) x = some r ↔ permits (trialAndEvidenceCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
