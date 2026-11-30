import TaxLaw.FederalRateYears
import TaxLaw.OmittedCommunity
import TaxLaw.UseOnReturn
import TaxLaw.CompetesAppropriation

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ReceiptsLaw

/-- One correctly includible but omitted share. Equitable liability relief
    requires separate agency action. It never reallocates income. -/
structure OmittedShare where
  tests : Omitted
  rules : Standard
  amount : Nat
  liabilityOnShare : Nat
  reliefGranted : Option Nat
  deriving Repr,ToJson,FromJson

def omissionShift (ca : Bool) (q : OmittedShare) :=
  (ifOmitted ca q.tests).shiftToOther && (!ca || (priorityOfLaw q.rules).2)

def omissionRelief (ca : Bool) (q : OmittedShare) : Option Nat :=
  if (ifOmitted ca q.tests).mayRelieve && (!ca || (priorityOfLaw q.rules).2) then
    q.reliefGranted.filter (· ≤ q.liabilityOnShare)
  else some 0

theorem no_relief_twice (ca : Bool) (q : OmittedShare) (h : omissionShift ca q) :
    omissionRelief ca q = some 0 := by
  have d := (obligatory_or_discretionary ca q.tests (ifOmitted ca q.tests)).mp rfl
  have w := d.2.1
  simp only [omissionShift, Bool.and_eq_true] at h
  have blocked : (ifOmitted ca q.tests).mayRelieve = false := by grind
  simp [omissionRelief,blocked]

def shiftEffect (ca : Bool) (x : OmittedShare) :=
  baseLine (omissionShift ca x) x.amount ++ taxLine (omissionShift ca x) "Include only in other spouse's gross income"

def reliefEffect (ca : Bool) (x : OmittedShare) :=
  let v := omissionRelief ca x
  let a := (ifOmitted ca x.tests).mayRelieve && (!ca || (priorityOfLaw x.rules).2)
  taxLine a "Agency may relieve liability" ++ baseLine (a && v.isSome) (v.getD 0) ++
    missingEstimate (a && v.isNone) "Check agency determination and amount against liability"

def federalCommunity (q : CommunityIncome × OmittedShare) : List EstimateLine :=
  let i := q.1
  let m := i.marriage
  let t := q.2
  let s := t.tests.omitted
  let r := ifOmitted false t.tests
  let localItem := i.localLaw != .none
  let item := localItem && i.communityUnderLaw
  let apart := conditions66 m
  let v := splitItem i
  [taxLine apart "Section 66(a) applies",taxLine m.marriedAtAnyPoint "Married this year",
   taxLine (m.noJointYearStartingOrEnding && m.apartAllYear) "Separation and filing tests",
   taxLine m.apartAllYear "Apart all year",taxLine m.noJointYearStartingOrEnding "No overlapping joint year",
   taxLine m.communityEarned911 "Community earned income",
   taxUnless true (m.payments.any (OrdinaryBase.transferred66 m.applyRegulatoryTransferExceptions)) "No counted transfer",
   [clause (item && apart) False (.signedDollars v.1),clause (item && apart) False (.signedDollars v.2)],
   taxLine r.mayDisallowCommunityBenefits "May deny taxpayer benefits for concealed income",
   taxLine r.shiftToOther "Mandatory allocation under regulations",
   taxLine s.notJoint "Separate return",taxLine (s.communityOmission && t.tests.attributableToOtherUnder879)
     "Omitted item allocable to other spouse under section 879(a)",
   taxLine s.noReasonOrKnowledge "Neither knowledge nor reason to know",taxLine s.inequitableToInclude "Inequitable inclusion",
   shiftEffect false t ++ reliefEffect false t,taxLine true "Apply section 66 definitions",
   taxLine m.communityEarned911 "Earned as defined by 911(d)(2)",taxLine item "Local community item",
   taxLine localItem "Law of state, foreign country or US possession"]

def stateCommunity (x : OmittedShare) : List EstimateLine :=
  let r := ifOmitted true x.tests
  let s := x.tests.omitted
  let pri := priorityOfLaw x.rules
  [taxLine (pri.2 && r.shiftToOther) "Mandatory allocation under FTB regulations",
   taxLine s.notJoint "Separate return",taxLine s.communityOmission "Includible community omission",
   taxLine s.noReasonOrKnowledge "Neither knowledge nor reason to know",
   taxLine s.inequitableToInclude "Inequitable inclusion" ++ shiftEffect true x,
   reliefEffect true x,taxLine (pri.2 && r.mayDisallowCommunityBenefits) "FTB may disallow community benefit",
   taxUnless x.rules.isTreasuryRuleUnder66c (!pri.1) "Apply compatible Treasury rule",
   taxLine pri.2 "Amended section applies" ++ missingEstimate (!pri.2) "Check law before amendment"]

def omittedCommunityShare : OmittedShare :=
  ⟨omittedGroup,⟨true,false,false,true,false⟩,10000,1200,none⟩

theorem prior_share_moves_in_california :
    omissionShift true omittedCommunityShare ∧ ¬omissionShift false omittedCommunityShare ∧
    omissionRelief false omittedCommunityShare = none ∧
    splitItem (wages66 true) = (84000,0) ∧ splitItem (wages66 false) = (42000,42000) := by decide

structure UseTaxLine where
  year : Nat
  subjectReturn : Bool
  personalReturn : Bool
  entered : Option Nat
  checkedNone : Bool
  checkedPaidDirect : Bool
  qualifiedReportedOnAcceptableReturn : Bool
  paymentAndCredits : Nat
  incomeTax : Nat
  boardReceivesForms : Bool
  workingDaysToAction : Nat
  approvesAndNotifies : Bool
  sendsRequiredEdits : Bool
  taxReceived : California.Date
  returnProcessed : California.Date
  deriving Repr,ToJson,FromJson

def zeroBoxes91 (x : UseTaxLine) := x.checkedNone != x.checkedPaidDirect
def completeUseTaxLine (x : UseTaxLine) := x.entered.any (fun q => q>0 || zeroBoxes91 x)

def reportingUse (x : UseTaxLine) : List EstimateLine :=
  let a := x.year≥2010 && x.subjectReturn
  let personal := a && x.year≥2017 && x.personalReturn
  let board := a && x.boardReceivesForms
  let timely := board && x.workingDaysToAction≤10
  let reported := a && x.qualifiedReportedOnAcceptableReturn && x.entered.isSome &&
    (!personal || completeUseTaxLine x)
  let due := x.entered.getD 0
  let v := Returns.applyFirst x.paymentAndCredits due x.incomeTax
  let b := reported && x.year≥2015
  let later := if x.taxReceived.stamp ≥ x.returnProcessed.stamp then x.taxReceived else x.returnProcessed
  let remitted := reported && v.toUse>0
  let days := x.taxReceived.valid && x.returnProcessed.valid
  [taxLine a "Revise eligible returns and instructions with Board approval",
   taxLine personal "Require use tax entries",
   baseLine (personal && x.entered.isSome) due ++ missingEstimate (personal && x.entered.isNone) "Enter number",
   taxLine (personal && x.entered==some 0 && zeroBoxes91 x)
     (if x.checkedNone then "No liability" else "Paid directly") ++
     missingEstimate (personal && x.entered==some 0 && !zeroBoxes91 x) "Choose exactly one box",
   taxLine board "Respond in ten working days" ++
     taxLine (board && !(timely && (x.approvesAndNotifies || x.sendsRequiredEdits))) "Response overdue or incomplete",
   taxLine (timely && x.approvesAndNotifies) "Approved with notice",
   taxLine (timely && x.sendsRequiredEdits) "Incorporate edits before approval",
   baseLine b v.toUse ++ baseLine b v.toIncome ++ baseLine b v.refund,
   taxLine b "Use tax priority applies",
   quarterDate (b && remitted && days) (California.Statute.plusDays 60 later) ++
     taxLine (a && due>0) "Transfer use tax received and administration information within 60 days of later event" ++
     missingEstimate (remitted && (!days || !b)) "Confirm dates and pre-2015 collection",
   taxLine a "Section operative",taxLine (a && x.year≥2011) "Chapter 14 applicable",
   taxLine (a && x.year≥2017) "Current return instructions applicable"]

def exampleUseTaxLine : UseTaxLine :=
  ⟨2025,true,true,some 240,false,false,true,810,700,true,10,true,false,⟨2026,4,8⟩,⟨2026,4,15⟩⟩

theorem zero_use_needs_one_choice (s : UseTaxLine) (z : s.entered = some 0) :
    completeUseTaxLine s ↔ s.checkedNone ≠ s.checkedPaidDirect := by
  simp [completeUseTaxLine,zeroBoxes91,z]

def competesPanel (q : StateCreditLaw.Committee) : List EstimateLine :=
  let law := StateCreditLaw.constituted q
  let t := StateCreditLaw.committeeAction q
  [taxUnless (q.treasurerOrDelegate && q.financeOrDelegate && q.goBizOrDelegateChairs &&
      q.speakerAndRulesAppointees) q.appointedLegislator "Panel constituted",
   taxLine law "Hear allocations and recaptures",taxLine t.1 "Vote on executed agreement",
   taxLine t.2.1 "Vote on recommended recapture",
   taxUnless q.memberRequestedNecessaryInformation q.applicantConsidersProtected "GO-Biz must provide information"]

end TaxLaw.IncomeDeductionsLaw
