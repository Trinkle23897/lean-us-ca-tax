import TaxLaw.MarketEntries
import TaxLaw.TaxCommittee

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
deriving instance Repr, ToJson, FromJson for AgencyFunds.Chamber
deriving instance Repr, ToJson, FromJson for AgencyFunds.Seat
deriving instance Repr, ToJson, FromJson for AgencyFunds.Inquiry
deriving instance Repr, ToJson, FromJson for AgencyFunds.Research
structure TaxCommitteeInquiry where
  senate : AgencyFunds.Chamber
  house : AgencyFunds.Chamber
  seat : AgencyFunds.Seat
  hearings : AgencyFunds.Inquiry
  research : AgencyFunds.Research
  vacancy : Bool
  specialAppropriation : Bool
  dcMeetingInSession : Bool
  necessaryExpenses : Nat
  deriving Repr, ToJson, FromJson
structure JointCommitteePower where
  balanced : Bool
  continueMember : Bool
  mayDesignate : Bool
  reimbursed : Nat
  hearing : Bool
  subpoena : Bool
  reviewGAO : Bool
  approveGAO : Bool
  stateReportDue : Bool
  generalData : Bool
  irsWithAuditReports : Bool
  deriving Repr, DecidableEq, ToJson
def jointCommitteePower (x : TaxCommitteeInquiry) : JointCommitteePower :=
  let (ok,stay,replace,_,_,expenses) :=
    AgencyFunds.composition (x.senate,x.house,x.seat,x.necessaryExpenses,x.dcMeetingInSession)
  let (_,hear,_,subpoena,gao,approve,_) := AgencyFunds.powers x.hearings
  let (general,returns,_) := AgencyFunds.researchAuthority x.research
  ⟨ok,stay,x.vacancy && replace,expenses,hear,subpoena,gao,approve,x.specialAppropriation,general,returns⟩
def taxCommitteeResponse (x : TaxCommitteeInquiry) := some (jointCommitteePower x)
def committeeExample (days : Nat) : TaxCommitteeInquiry :=
  ⟨⟨true,3,2⟩,⟨true,3,2⟩,⟨true,true,false,true,days,true,false,false⟩,
    ⟨true,true,true,true,false,true⟩,⟨true,true,true,true⟩,true,true,false,700⟩
theorem recess_requires_more_than_two_weeks :
    !(jointCommitteePower (committeeExample 14)).mayDesignate ∧
    (jointCommitteePower (committeeExample 15)).mayDesignate := by decide +kernel

def selectCommitteeRows (x : TaxCommitteeInquiry) : TradeRows :=
  let v := jointCommitteePower x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let s := x.seat

  [[countIf v.balanced 10],
   [ok (AgencyFunds.halfCommittee x.senate)],
   [ok (AgencyFunds.halfCommittee x.house)],
   [ok v.continueMember],
   [ok (s.houseSeat && s.atCongressExpirationReelectedToHouse)],
   [traceIf x.vacancy "Powers continue"],
   [traceIf x.vacancy "Powers continue"],
   [ok (x.vacancy && !v.mayDesignate)],
   [ok (v.mayDesignate && s.recessDays > 14 && s.newPersonOnSelectingCommittee)],
   [ok (v.mayDesignate && s.houseSeat && s.atExpirationWasOnWaysMeansAndReelected)],
   [val true v.reimbursed]]

def committeeProceedingsRows (x : TaxCommitteeInquiry) : TradeRows :=
  let v := jointCommitteePower x
  let ok (b : Bool) := traceIf b "Applicable"

  List.flatten
    [[[checkIf true "§6103(f)"],
      [ok v.hearing],
      [ok v.hearing],
      [ok v.subpoena]],
     List.replicate 5 [ok v.hearing],
     [[ok v.reviewGAO, traceIf v.approveGAO "Approve request"]]]

def committeeDutiesRows (x : TaxCommitteeInquiry) : TradeRows :=
  let v := jointCommitteePower x
  let ok (b : Bool) := traceIf b "Applicable"

  List.flatten
    [List.replicate 3 [traceIf true "Investigate system and administration"],
     [[ok x.hearings.deemedAdvisable],
      [traceIf true "Investigate and publish simplification measures"],
      [traceIf true "Investigate and publish simplification measures"],
      [traceIf true "Report to Finance and Ways and Means"],
      [countIf v.stateReportDue 1],
      [checkIf true "§6405"]]]

def directCommitteeDataRows (x : TaxCommitteeInquiry) : TradeRows :=
  let v := jointCommitteePower x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.generalData, traceIf v.irsWithAuditReports "Returns with audit action report"],
   [traceIf (v.generalData || v.irsWithAuditReports) "Duty to furnish regardless of reorganization"],
   [traceIf (v.generalData || v.irsWithAuditReports) "Duty to furnish regardless of reorganization"]]

def committeeInquiryCalcRule (k : String) (x : TaxCommitteeInquiry) : Option (Resolution JointCommitteePower) := do
  guard (["US:8002","US:8021","US:8022","US:8023"].contains k)
  let r ← taxCommitteeResponse x
  return .onlyWhen true r r

theorem committeeInquiryCalc_exact (k : String) (x : TaxCommitteeInquiry) (r : JointCommitteePower) :
    resolve (committeeInquiryCalcRule k) x = some r ↔ permits (committeeInquiryCalcRule k) x r :=
  prescribed_effect _ _ _

inductive CommitteeInquiryQuestion where
  | selectCommittee (facts : TaxCommitteeInquiry)
  | committeeProceedings (facts : TaxCommitteeInquiry)
  | committeeDuties (facts : TaxCommitteeInquiry)
  | directCommitteeData (facts : TaxCommitteeInquiry)
  deriving Repr, ToJson, FromJson

def committeeInquiryPlan : CommitteeInquiryQuestion → Plan TradeEffect
  | .selectCommittee x => ⟨"US:8002",selectCommitteeRows x⟩
  | .committeeProceedings x => ⟨"US:8021",committeeProceedingsRows x⟩
  | .committeeDuties x => ⟨"US:8022",committeeDutiesRows x⟩
  | .directCommitteeData x => ⟨"US:8023",directCommitteeDataRows x⟩

abbrev committeeInquiryRule := readPlan committeeInquiryPlan
theorem committeeInquiry_cases (k : String) (x : CommitteeInquiryQuestion) (v : Judgments TradeEffect) :
    resolve (committeeInquiryRule k) x = some v ↔ permits (committeeInquiryRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
