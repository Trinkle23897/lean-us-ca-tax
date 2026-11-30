import TaxLaw.ReadingEveryParagraph
import TaxLaw.ImputedUnderpayments
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
def endJanuary (year : Nat) : Date := ⟨year+1,1,31⟩

structure ShareFishing where
  catchTakingBoatWithOwnerArrangement : Bool
  excluded3121b3A : Bool
  takesCatchInKind : Bool
  sharedProceedsCents : Option Nat
  dependsOnCatch : Bool
  additionalCashOnTripCents : Nat
  contingentOnMinimumCatch : Bool
  traditionalAdditionalDutiesOnly : Bool
  -- Average over trips in the preceding four calendar quarters,
  -- for each boat involved. An independent determination also suffices.
  crewSizesByTrip : List (List Nat)
  customarilySmallCrewOtherwiseEstablished : Bool
  coveredByUIC13009o : Bool
  deriving Repr,ToJson,FromJson

def smallBoat (counts : List Nat) := !counts.isEmpty && counts.sum < 10*counts.length
def report6050A (p : ShareFishing) :=
  p.catchTakingBoatWithOwnerArrangement && !p.excluded3121b3A &&
  (p.takesCatchInKind || p.sharedProceedsCents.isSome) && p.dependsOnCatch &&
  (p.additionalCashOnTripCents==0 || (p.additionalCashOnTripCents≤10000 &&
     p.contingentOnMinimumCatch && p.traditionalAdditionalDutiesOnly)) &&
  (p.customarilySmallCrewOtherwiseEstablished || (!p.crewSizesByTrip.isEmpty && p.crewSizesByTrip.all smallBoat))

inductive AllocationKind where
 | patronageDividend | nonpatronage1382c2A | redemption1382b2 | redemption1382c2B
 | retain1388f | redemption1382b4 | other
 deriving Repr,ToJson,FromJson,DecidableEq

inductive AllocationForm where
 | money | noticeQualified | certificateQualified | noticeNonqualified | otherProperty
 deriving Repr,ToJson,FromJson,DecidableEq

structure AllocatedAmount where
  kind : AllocationKind
  form : AllocationForm
  statedCents : Nat
  marketCents : Nat
  disclosedPatronageDividendRebateRefundCACents : Option Nat
  deriving Repr,ToJson,FromJson

def allocationMeasure (p : AllocatedAmount) :=
 match p.form with
 | .money | .noticeQualified | .certificateQualified => p.statedCents
 | _ => p.marketCents

structure PatronYear where
  year : Nat
  subchapterT1 : Bool
  exempt521 : Bool
  is1381a1 : Bool
  foreignCoopUnderRegulatoryExclusion : Bool
  foreignPayeeUnderRegulatoryExclusion : Bool
  retailPersonalFamilyUseApprovedOnApplication : Bool
  incorporated : Bool
  exemptInCalifornia23701Article : Bool
  belowFloorAgencyRequiresReport : Bool
  perPatron : List AllocatedAmount
  deriving Repr,ToJson,FromJson

def federallyAllocated (q : PatronYear) (p : AllocatedAmount) : Bool :=
 match p.kind with
 | .patronageDividend => p.form  !=  .noticeNonqualified
 | .nonpatronage1382c2A => q.exempt521 && p.form  !=  .noticeNonqualified
 | .redemption1382c2B => q.is1381a1
 | .redemption1382b2 | .redemption1382b4 => true
 | .retain1388f => p.form == .certificateQualified
 | .other => false

def total6044 (q : PatronYear) :=
  ((q.perPatron.filter (federallyAllocated q)).map allocationMeasure).sum
def total18640 (q : PatronYear) :=
  (q.perPatron.filterMap (·.disclosedPatronageDividendRebateRefundCACents)).sum
def exempt6044 (q : PatronYear) :=
 q.foreignCoopUnderRegulatoryExclusion || q.foreignPayeeUnderRegulatoryExclusion ||
   q.retailPersonalFamilyUseApprovedOnApplication
def patronNeeds (ca : Bool) (q : PatronYear) :=
  let covered := if ca then q.incorporated && !q.exemptInCalifornia23701Article
     else q.subchapterT1 && !exempt6044 q
  let money := if ca then total18640 q else total6044 q
  covered && money>0 && (q.belowFloorAgencyRequiresReport || money≥if ca then 10000 else 1000)

inductive OtherStatement where
 | boatIRS (year : Nat) (worker : ShareFishing)
 | boatFTB (year : Nat) (worker : ShareFishing)
 | coopIRS (patron : PatronYear)
 | coopFTB (patron : PatronYear)
 deriving Repr,ToJson,FromJson

def amountReporting : OtherStatement → Plan AuditOutcome
 | .boatIRS year p =>
   let needed := report6050A p
   ⟨"US:6050A",[
    [clause needed False (.instruct "Boat operator reports to Treasury as prescribed.")],
    [clause needed False (.instruct "Identify every covered worker.")],
    [clause needed False (.instruct "Report the percentages of catch going to each worker and to the operator.")],
    [clause (needed ∧ p.takesCatchInKind) False (.instruct "Specify type, weight and prescribed valuation details.")],
    [clause (needed ∧ p.sharedProceedsCents.isSome) False (.cents (p.sharedProceedsCents.getD 0))],
    [clause (needed ∧ p.additionalCashOnTripCents>0) False (.cents p.additionalCashOnTripCents)],
    [clause needed False (.instruct "Furnish each named person a written statement of their reported information."),
     clause needed False (.deadline (some (endJanuary year)))]]⟩
 | .boatFTB year p =>
   let needed := p.coveredByUIC13009o
   ⟨"18644",[
    [clause needed False (.instruct "Boat operator reports to FTB as prescribed.")],
    [clause needed False (.instruct "Identify every covered worker.")],
    [clause needed False (.instruct "Report the percentages of catch going to each worker and to the operator.")],
    [clause (needed ∧ p.takesCatchInKind) False (.instruct "Specify type, weight and prescribed valuation details.")],
    [clause (needed ∧ p.sharedProceedsCents.isSome) False (.cents (p.sharedProceedsCents.getD 0))],
    [clause needed False (.instruct "Furnish each named person a written statement of their reported information."),
     clause needed False (.deadline (some (endJanuary year)))]]⟩
 | .coopIRS q =>
   let eligible := q.perPatron.filter (federallyAllocated q)
   let total := total6044 q
   let needed := patronNeeds false q
   ⟨"US:6044",[
    [clause (needed ∧ total≥1000) False (.instruct "Return annual aggregate and payee name and address.")],
    [clause (needed ∧ total<1000) False (.instruct "Report the smaller aggregate and payee as required.")],
    [clause True False (.cents total)],
    [clause True False (.check (eligible.any (fun x => x.kind == .patronageDividend)))],
    [clause True False (.check (eligible.any (fun x => x.kind == .nonpatronage1382c2A)))],
    [clause True False (.check (eligible.any (fun x => x.kind == .redemption1382b2))),
     clause True False (.check (eligible.any (fun x => x.kind == .redemption1382c2B)))],
    [clause True False (.check (eligible.any (fun x => x.kind == .retain1388f)))],
    [clause True False (.check (eligible.any (fun x => x.kind == .redemption1382b4)))],
    [clause True False (.check (q.foreignCoopUnderRegulatoryExclusion || q.foreignPayeeUnderRegulatoryExclusion))],
    [clause True False (.check (q.foreignCoopUnderRegulatoryExclusion))],
    [clause True False (.check (q.foreignPayeeUnderRegulatoryExclusion))],
    [clause q.retailPersonalFamilyUseApprovedOnApplication False (.instruct "Grant reporting exemption upon application and Treasury determination.")],
    [clause True False (.components (eligible.map allocationMeasure))],
    [clause True False (.instruct "Value other property at fair market value.")],
    [clause True False (.instruct "Qualified notices and retain certificates use stated dollars.")],
    [clause needed False (.instruct "Furnish a written statement to each named person.")],
    [clause needed False (.instruct "Include cooperative contact name, address and phone number.")],
    [clause needed False (.cents total)],
    [clause needed False (.deadline (some (endJanuary q.year))),
     clause needed False (.instruct "Deliver in person or by first-class statement mailing with adequate notice as prescribed.")]]⟩
 | .coopFTB q =>
   let needed := patronNeeds true q
   let total := total18640 q
   ⟨"18640",[
    [clause (q.incorporated ∧ total>0) q.exemptInCalifornia23701Article (.instruct "Render a correct corporation return with perjury declaration.")],
    [clause needed False (.instruct "Give patron name and address.")],
    [clause needed False (.cents total)],
    [clause (needed ∧ q.belowFloorAgencyRequiresReport) False (.instruct "Report all patronage dividends, refunds and rebates with perjury declaration."),
     clause True False (.check (q.exemptInCalifornia23701Article))],
    [clause needed False (.instruct "Furnish written statement to each named person.")],
    [clause needed False (.instruct "Include cooperative name, address and telephone number.")],
    [clause needed False (.cents total)],
    [clause needed False (.deadline (some (endJanuary q.year))),
     clause needed False (.instruct "Deliver as prescribed in person or by separate first-class mailing with adequate notice.")],
    [clause (q.year+1≥1999) False (.instruct "Apply amendments for information returns due since January 1, 1999.")]]⟩

def seaCrew (cash : Nat) : ShareFishing :=
   ⟨true,false,true,none,true,cash,true,true,[[9,10]],false,true⟩
def allocationTest (cents : Nat) : PatronYear :=
   ⟨2025,true,false,false,false,false,false,true,false,false,
      [⟨.patronageDividend,.noticeQualified,cents,500,some cents⟩]⟩

theorem extra_duty_boundary :
  report6050A (seaCrew 10000) ∧ ¬report6050A (seaCrew 10001) := by decide +kernel
theorem different_reporting_floors :
  patronNeeds false (allocationTest 1000) && !patronNeeds true (allocationTest 9999) &&
    patronNeeds true (allocationTest 10000) := by decide +kernel


abbrev OtherStatementOutcome := Judgments AuditOutcome
abbrev boatsAndCooperativesRule := readPlan amountReporting

theorem boatsAndCooperatives_cases (k : String) (x : OtherStatement) (v : OtherStatementOutcome) :
    resolve (boatsAndCooperativesRule k) x=some v ↔ permits (boatsAndCooperativesRule k) x v :=
  prescribed_effect (boatsAndCooperativesRule k) x v
end TaxLaw.HouseholdCreditsLaw
