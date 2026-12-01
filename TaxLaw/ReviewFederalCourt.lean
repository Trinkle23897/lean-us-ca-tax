import TaxLaw.ReviewFederalBasics
import TaxLaw.TaxCourtFinalMandates

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open California.Statute (plusDays)
open BusinessCreditsLaw (DecisionReview dispositionDate successfulAppeal)

structure MarshalRequest where
  lawfulCourtProcess : Bool
  sittingInDistrict : Bool
  chiefJudgeRequestsAttendance : Bool
  chiefJudgeRequestsSecurity : Bool
  criminalIntimidationImpedingProceeding : Bool
  deriving Repr, ToJson, FromJson

def marshalTerms (x : MarshalRequest) : Findings :=
  [whenTrue x.lawfulCourtProcess (.right "Tax Court has the assistance available to a United States court"),
   whenTrue (x.sittingInDistrict && x.chiefJudgeRequestsAttendance)
     (.duty "Marshal must attend the session in that district"),
   whenTrue (x.sittingInDistrict && x.chiefJudgeRequestsSecurity && x.criminalIntimidationImpedingProceeding)
     (.right "Marshal may provide security in the interests of justice"),
   give (.right "US Marshals Service retains final authority over security requirements")]

def courtAssistance : Rule := follow "Session, district and requests by the Chief Judge"
  marshalTerms ⟨true,true,true,true,false⟩

theorem attendance_independent_of_intimidation :
    ((marshalTerms ⟨true,true,true,true,false⟩).map judge)[1]? =
      some (.enacted (.duty "Marshal must attend the session in that district")) ∧
    ((marshalTerms ⟨true,true,true,true,false⟩).map judge)[2]? = some .unmet := by decide +kernel

inductive Cause7443 where
  | inefficiency | neglectOfDuty | malfeasanceInOffice | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure JudicialComplaint where
  taxCourtJudgeOrSpecialTrialJudge : Bool
  specialTrialJudge : Bool
  councilInquiryPossibleRemoval : Option Cause7443
  cannotResolveConsistentlyWithJustice : Bool
  referredOrCertified : Bool
  noticeContraryToJustice : Bool
  judgeOrComplainantAggrievedBy354Action : Bool
  conferenceFindsPossibleRemoval : Option Cause7443
  noticeAndOpportunityForPublicHearing : Bool
  establishedCause : Cause7443
  deriving Repr, ToJson, FromJson

def mandatoryCertification (x : JudicialComplaint) :=
  x.taxCourtJudgeOrSpecialTrialJudge &&
    (x.councilInquiryPossibleRemoval.any (· != .other) || x.cannotResolveConsistentlyWithJustice)

def complaintTerms (x : JudicialComplaint) : Findings :=
  let covered := x.taxCourtJudgeOrSpecialTrialJudge
  let conference := covered && x.referredOrCertified
  [give (.duty "Tax Court must provide complaint, investigation and resolution rules consistent with 28 USC chapter 16"),
   whenTrue covered (.right "Exercise judicial council powers and refer complaint, record and recommendations"),
   whenTrue (mandatoryCertification x) (.duty "Promptly certify finding with complaint and record to Judicial Conference"),
   exceptWhen conference x.noticeContraryToJustice (.duty "Give complainant and judge immediate written notice of referral"),
   whenTrue (covered && x.judgeOrComplainantAggrievedBy354Action) (.right "Petition Judicial Conference for review under §357"),
   whenTrue conference (.duty "Conference considers proceedings and acts by majority vote"),
   whenTrue (conference && x.conferenceFindsPossibleRemoval.any (· != .other))
     (.duty "Judicial Conference certifies and transmits determination and record to President"),
   whenTrue (covered && !x.specialTrialJudge && x.noticeAndOpportunityForPublicHearing && x.establishedCause != .other)
     (.right "President may remove a Tax Court judge on §7443(f) grounds")]

def removalProceeding : JudicialComplaint :=
  ⟨true,false,some .neglectOfDuty,false,true,false,true,some .neglectOfDuty,false,.other⟩

def judgeComplaints : Rule :=
  follow "Subject, complaints and investigations, statutory causes and decisions of council and conference"
    complaintTerms removalProceeding

theorem referral_precedes_removal :
    mandatoryCertification removalProceeding ∧
    mandatoryCertification {removalProceeding with councilInquiryPossibleRemoval := some .other} = false ∧
    ((complaintTerms removalProceeding).map judge)[7]? = some .unmet := by decide +kernel

structure CourtSalary where
  clerkOrEmployee : Bool
  feasibleComparableRangeCents : Option (Nat × Nat)
  proposedAnnualPayCents : Nat
  deriving Repr, ToJson, FromJson

def salaryTerms (x : CourtSalary) : Findings :=
  [whenTrue x.clerkOrEmployee (.right "Fix and adjust compensation without 5 USC ch.51, ch.53 subch.III or §5373"),
   whenTrue x.clerkOrEmployee (.duty "Match comparable Article III court rates to the maximum extent feasible")] ++
  if !x.clerkOrEmployee then []
  else withFact "Feasible range for a comparable Article III position"
    (x.feasibleComparableRangeCents.filter (fun (a,b) => a ≤ b)) fun (lo,hi) =>
    [test "Within the comparable range" (lo ≤ x.proposedAnnualPayCents && x.proposedAnnualPayCents ≤ hi)]

def courtSalary : Rule := follow "Employee, proposed annual pay and comparable rate range"
  salaryTerms ⟨true,some (8100000,9200000),9000000⟩

theorem salary_above_comparable_range :
    ((salaryTerms ⟨true,some (8100000,9200000),9200001⟩).map judge)[2]? =
      some (.enacted (.finding "Within the comparable range" false)) ∧
    ((salaryTerms ⟨true,none,9200001⟩).map judge).length = 3 := by decide +kernel

/-- Topics summarize the cited numbered provisions. The test checks coverage of the
    personnel system. -/
def meritTopics := [
  "Merit and open competition", "Equitable treatment with privacy and constitutional rights",
  "Equal pay and performance incentives", "Integrity, conduct and public interest",
  "Efficient and effective workforce", "Performance retention, correction and separation",
  "Effective training", "Protection against favoritism and political coercion or interference",
  "Protection from reprisal for lawful disclosures"]

def prohibitedTopics := [
  "Discrimination", "Improper recommendations", "Political coercion or reprisal",
  "Deceiving or obstructing competition", "Influencing withdrawal from competition",
  "Unauthorized advantage or preference", "Nepotism", "Retaliation for whistleblowing",
  "Retaliation for rights, assistance, cooperation or refusal of unlawful orders",
  "Discrimination based on unrelated conduct", "Knowing violation of veterans' preference",
  "Violation of laws or rules implementing merit principles", "Unlawful nondisclosure conditions",
  "Medical-record access in furtherance of prohibited practices"]

structure PersonnelSystem where
  principlesIncluded2301b : List Nat
  practicesProhibited2302b : List Nat
  employeePreferenceEligible : Bool
  deriving Repr, ToJson, FromJson

def outstandingTopics (topicList : List String) (adopted : List Nat) :=
  (topicList.zipIdx 1).filter (fun (_,i) => !adopted.contains i)

def personnelTerms (x : PersonnelSystem) : Findings :=
  let principles := outstandingTopics meritTopics x.principlesIncluded2301b
  let practices := outstandingTopics prohibitedTopics x.practicesProhibited2302b
  [test "All §2301(b) principles included" principles.isEmpty,
   test "All §2302(b) practices prohibited" practices.isEmpty,
   whenTrue x.employeePreferenceEligible (.duty "Give preferences consistent with executive branch preferences")] ++
  principles.map (fun (topic,i) => give (.duty s!"Include 5 USC §2301(b)({i}) {topic}")) ++
  practices.map (fun (topic,i) => give (.duty s!"Prohibit 5 USC §2302(b)({i}) {topic}"))

def courtPolicy : Rule := follow "Paragraphs incorporated in personnel system and executive preference eligibility"
  personnelTerms ⟨List.range' 1 9,List.range' 1 13,true⟩

theorem duplicate_prohibition_does_not_supply_omitted_one :
    ((outstandingTopics prohibitedTopics (13 :: List.range' 1 13)).map Prod.snd) = [14] ∧
    outstandingTopics meritTopics (List.range' 1 9) = [] := by decide +kernel

structure IssuedMandate where
  issued : Date
  recalled : Option Date
  finalMandate : Option Date
  deriving Repr, ToJson, FromJson

def operativeMandate (x : IssuedMandate) : Option Date := do
  guard x.issued.valid
  match x.recalled with
  | none => return x.issued
  | some recalledAt =>
    guard (recalledAt.valid && x.issued.stamp ≤ recalledAt.stamp)
    if (plusDays 30 x.issued).stamp < recalledAt.stamp then return x.issued
    x.finalMandate.filter (fun d => d.valid && recalledAt.stamp ≤ d.stamp)

def recalledMandate : IssuedMandate := ⟨⟨2026,3,10⟩,some ⟨2026,4,9⟩,some ⟨2026,4,28⟩⟩

def finalMandate : Rule := follow "Original issue date, recall before expiry of day 30 and final mandate"
  (fun (m,review) => withFact "Final mandate after a timely recall" (operativeMandate m) fun d =>
    [give (.date d)] ++
    if review.stage == BusinessCreditsLaw.MandateStage.supremeAffirm then
      reportedDate "§7481 finality after affirmation by the Supreme Court"
        (dispositionDate {review with operativeDate := some d})
    else [])
  (recalledMandate,({successfulAppeal with stage := .supremeAffirm} : DecisionReview))

theorem early_and_late_recall :
    operativeMandate recalledMandate = recalledMandate.finalMandate ∧
    operativeMandate {recalledMandate with finalMandate := none} = none ∧
    operativeMandate {recalledMandate with recalled := some ⟨2026,4,10⟩} =
      some recalledMandate.issued := by decide +kernel

def frapApplies (number : Nat) : Bool :=
  1 ≤ number && number ≤ 48 && number != 35 &&
    !([4,6,7,8,9,15,16,17,18,19,20,22,23].contains number)

def taxAppealRules : Rule := follow "Federal Rule of Appellate Procedure number"
  (fun n => [give (.duty "Apply the rules prescribed by the Supreme Court under 28 USC §2072"),
    test "Integer-numbered appellate rule applicable under FRAP 14" (frapApplies n),
    whenTrue (n == 35) (.reference "FRAP 40 (former Rule 35)"),
    give (.reference "Federal Rules of Appellate Procedure 13–14")]) 13

theorem tax_appeal_timing_rule :
    frapApplies 4 = false ∧ frapApplies 13 ∧ frapApplies 20 = false ∧ frapApplies 21 :=
  by decide +kernel

structure ReviewConditions where
  courtRequiredUndertaking : Bool
  undertakingMadeOrFiled : Bool
  affirmed : Bool
  primarilyForDelay : Bool
  frivolousOrGroundless : Bool
  deriving Repr, ToJson, FromJson

def sanction7482 (x : ReviewConditions) :=
  x.affirmed && (x.primarilyForDelay || x.frivolousOrGroundless)

def appealConditions : Rule := follow "Court undertaking, disposition and findings on delay or frivolousness"
  (fun x : ReviewConditions =>
    [whenTrue x.courtRequiredUndertaking (.duty "Make or file required undertakings even where §7483 is met"),
     test "Required undertaking still outstanding" (x.courtRequiredUndertaking && !x.undertakingMadeOrFiled),
     whenTrue (sanction7482 x) (.right "Court of Appeals or Supreme Court may order a penalty payable to the United States")])
  ⟨true,false,true,false,true⟩

theorem sanction_requires_affirmance (x : ReviewConditions) (h : x.affirmed = false) :
    sanction7482 x = false := by simp [sanction7482, h]

end TaxLaw.ReviewFederal
