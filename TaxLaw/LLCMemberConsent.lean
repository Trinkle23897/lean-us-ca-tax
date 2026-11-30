import TaxLaw.ReadingEveryParagraph
import TaxLaw.PartnersAndStatements
import TaxLaw.RelatedLoss
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
inductive OwnerKind where
 | individual | cCorp | sCorp | fiduciary | partnershipOrLLC
 deriving Repr,ToJson,FromJson,DecidableEq

-- 2025 Form 568 Schedule T. These are payment rates before the
-- member's own tax liability, return, and other withholding obligations.
def scheduleTRate : OwnerKind → Nat
 | .cCorp => (California.Enterprise.cRate false).toNat
 | .sCorp => 150
 | _ => 1230

structure LLCConsent where
  ownerKind : OwnerKind
  nonresident : Bool
  priorValidAgreement : Bool
  newAgreementTimelyAttached : Bool
  ownerConsentIncluded : Bool
  stateShareCents : Int
  member18662AlreadyRemitted : Nat
  paidForThisMember : Nat
  paymentTooLate : Bool
  filedAndPaidOnTimePersonally : Bool
  llcSettledInterestAndPenalty : Bool
  deriving Repr,ToJson,FromJson

inductive LLCStatus where
 | partnership | disregarded | corporation
 deriving Repr,ToJson,FromJson,DecidableEq

def consentMissing (kind : LLCStatus) (x : LLCConsent) : Bool :=
 match kind with
 | .partnership => x.nonresident && !x.priorValidAgreement && !x.newAgreementTimelyAttached
 | .disregarded => !x.ownerConsentIncluded
 | .corporation => false

-- Exact numerator in hundredths of a basis point of one dollar (1/10,000
-- cent). Floor at zero per member, before aggregating across the LLC.
def memberRemittance (kind : LLCStatus) (x : LLCConsent) : Nat :=
 if consentMissing kind x then
   scheduleTRate x.ownerKind * x.stateShareCents.toNat - 10000*x.member18662AlreadyRemitted
 else 0

def penaltyOrInterestLLC (kind : LLCStatus) (x : LLCConsent) : Bool :=
    memberRemittance kind x>0 && !x.filedAndPaidOnTimePersonally &&
      (x.paymentTooLate || x.paidForThisMember*10000<memberRemittance kind x)

def earlierOwner (x : LLCConsent) := x.ownerKind == .sCorp || x.ownerKind == .partnershipOrLLC

structure MemberReturns where
   period : PartnershipFiling
   classification : LLCStatus
   firstPeriodSubject17941 : Bool
   liable17941b : Bool
   members : List LLCConsent
   deriving Repr,ToJson,FromJson

inductive LLCResult where
 | required (action : String)
 | due (date : BbaEffect)
 | payments10000thCent (byOwner : List Nat) (total : Nat)
 | creditsCents (byOwner : List Nat)
 | consequencesApply (perOwner : List Bool)
 | differentYear | singleOwnerRequired
 deriving Repr,DecidableEq,ToJson

def remittedT (q : MemberReturns) := q.members.map (memberRemittance q.classification)
def owingScheduleT (q : MemberReturns) :=
    LLCResult.payments10000thCent (remittedT q) (remittedT q).sum
def liableLLC (q : MemberReturns) :=
    LLCResult.consequencesApply (q.members.map (penaltyOrInterestLLC q.classification))

inductive LLCReporting where
 | return568 (q : MemberReturns)
 deriving Repr,ToJson,FromJson

def memberReturnPlan : LLCReporting → Plan LLCResult
 | .return568 q =>
   let p := q.period
   let modern := periodValid p && p.taxYearStart.year≥2016
   let here := modern && here568 p
   let single := here && q.classification == .disregarded
   let validSingle := single && q.members.length==1
   let early := q.members.any earlierOwner
   let firm := here && q.classification == .partnership
   let members := q.members
   let nominee := firm && p.nominee
   let newAgreement := firm && members.any (fun x => x.nonresident && !x.priorValidAgreement)
   let paying := firm || validSingle
   let original := {p with authorizedDue:=none}
   ⟨"18633.5",[
    [clause firm False (.required "Member signs perjury declaration reporting gross income, Part 10 deductions, owner identity including TIN and distributive shares."),
     clause firm False (.due (partnersDue p 3)),
     clause (firm ∧ ¬p.california.doesBusiness ∧ q.liable17941b) False (.required "Use FTB prescribed extent of the required information.")],
    [clause firm False (.required "Give prescribed information to all interest holders by the return due date.")],
    [clause nominee False (.required "Perform both nominee duties.")],
    [clause nominee False (.required "Identify owner to LLC by name, address, TIN and additional prescribed information.")],
    [clause nominee False (.required "Transmit LLC statement to owner.")],
    [clause (firm ∧ p.unrelatedTrade512) False (.required "Furnish separate section 6031(d) business items.")],
    [clause newAgreement False (.required "Obtain nonresident agreement to file, timely pay and accept collection jurisdiction. LLC may recover its payments."),
     clause firm False (owingScheduleT q),
     clause (firm ∧ (remittedT q).sum>0) False (.due (partnersDue original 3))],
    [clause paying False (liableLLC q),
     clause paying False (.required "Apply sections 19101 and 19132 to late or missing payments. Payment of both by LLC extinguishes matching member liability."),
     clause paying False (.consequencesApply (members.map (·.llcSettledInterestAndPenalty)))],
    [clause paying False (.consequencesApply (members.map (·.filedAndPaidOnTimePersonally)))],
    [clause newAgreement False (.due (partnersDue p 3))],
    [clause (firm ∧ q.firstPeriodSubject17941) False (.due (partnersDue p 3))],
    [clause newAgreement False (.due (partnersDue p 3))],
    [clause paying False (.creditsCents (members.map (·.paidForThisMember)))],
    [clause (modern ∧ q.classification = .corporation) False (.required "Returns under Part 10.2 and applicable taxes under Part 11.")],
    [clause validSingle False (.required "Report 17941 and 17942 information, owner name, TIN, owner's consent to jurisdiction and administrative data."),
     clause (single ∧ ¬validSingle) False .singleOwnerRequired],
    [clause validSingle False (owingScheduleT q),
     clause (validSingle ∧ (remittedT q).sum>0) False (.due (partnersDue original (if early then 3 else 4)))],
    [clause validSingle early (.due (partnersDue p 4))],
    [clause (validSingle ∧ early) False (.due (partnersDue p 3))],
    [clause validSingle False (.required "Use owner's tax year for 17941 and 17942.")],
    [clause (p.taxYearStart.year≥2005) False (.required "Apply chapter 264 amendments.")],
    [clause (¬modern) False .differentYear,
     clause modern False (.required "Apply post-2015 return rules.")]]⟩

def nonconsenting (withheld : Nat) : LLCConsent :=
   ⟨.individual,true,false,false,false,1000000,withheld,0,true,false,false⟩
def twoNonresidents : MemberReturns :=
   ⟨nonregisteredSourceLLC true,.partnership,true,true,[nonconsenting 145000,nonconsenting 90000]⟩

theorem member_specific_floor :
   remittedT twoNonresidents=[0,10000*33000] := by decide +kernel

theorem timely_member_blocks_late_charge (k : LLCStatus) (x : LLCConsent)
    (h : x.filedAndPaidOnTimePersonally) : penaltyOrInterestLLC k x=false := by
   simp [penaltyOrInterestLLC,h]

def soleSMLOwner (filer : OwnerKind) : MemberReturns :=
   {twoNonresidents with classification:= .disregarded,members:=[{nonconsenting 0 with ownerKind:=filer}]}


abbrev LLCReportingOutcome := Judgments LLCResult
abbrev memberConsentRule := readPlan memberReturnPlan

theorem memberConsent_cases (k : String) (x : LLCReporting) (v : LLCReportingOutcome) :
    resolve (memberConsentRule k) x=some v ↔ permits (memberConsentRule k) x v :=
  prescribed_effect (memberConsentRule k) x v
end TaxLaw.HouseholdCreditsLaw
