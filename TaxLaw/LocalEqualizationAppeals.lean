import TaxLaw.EqualizationEvidence
import TaxLaw.CountyEqualizerTerms
import TaxLaw.ReferralsForEqualization
import TaxLaw.CountyAppraisalCredentials
import TaxLaw.DistrictEqualizationBasis
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CountyDocketQuestion where
  | ca1603 (facts : AnnualAppeal)
  | ca1603x5 (facts : AppealIdentity × List AppealIdentity × Bool)
  | ca1604 (facts : DecisionCase)
  | ca1605 (facts : IrregularAppeal)
  | ca1605x5 (facts : HearingIssue)
  | ca1606 (facts : EvidenceExchange)
  | ca1609x4 (facts : EvidenceExchange)
  | ca1601 (facts : LocalHearing)
  | ca1610x8 (facts : LocalHearing)
  | ca1611x5 (facts : LocalHearing)
  | ca1614 (facts : LocalHearing)
  | ca1616 (facts : LocalHearing)
  | ca1630 (facts : LocalHearing)
  | ca1752x4 (facts : LocalHearing)
  deriving Repr, ToJson, FromJson

def countyDocketPlan : CountyDocketQuestion → Plan RegionalEffect
  | .ca1603 x => annualAppealRows "1603" x
  | .ca1603x5 x => duplicateAppealRows "1603.5" x
  | .ca1604 x => decisionClockRows "1604" x
  | .ca1605 x => irregularRows "1605" x
  | .ca1605x5 x => issueHearingRows "1605.5" x
  | .ca1606 x => exchangeEvidenceRows "1606" x
  | .ca1609x4 x => exchangeEvidenceRows "1609.4" x
  | .ca1601 x => localBoardRows "1601" x
  | .ca1610x8 x => localBoardRows "1610.8" x
  | .ca1611x5 x => localBoardRows "1611.5" x
  | .ca1614 x => localBoardRows "1614" x
  | .ca1616 x => localBoardRows "1616" x
  | .ca1630 x => localBoardRows "1630" x
  | .ca1752x4 x => localBoardRows "1752.4" x

abbrev countyDocketRule := readPlan countyDocketPlan
theorem countyDocket_cases (key : String) (x : CountyDocketQuestion) (v : Judgments RegionalEffect) :
    resolve (countyDocketRule key) x = some v ↔ permits (countyDocketRule key) x v :=
  prescribed_effect _ _ _

inductive StaffingAppealsQuestion where
  | ca1622x1 (facts : BoardOffice)
  | ca1622x2 (facts : BoardOffice)
  | ca1623 (facts : BoardOffice)
  | ca1624 (facts : BoardNomination)
  | ca1624x1 (facts : BoardNomination)
  | ca1624x05 (facts : BoardNomination)
  | ca1624x01 (facts : MemberTraining)
  | ca1624x02 (facts : MemberTraining)
  | ca1612x7 (facts : InsiderHearing)
  | ca1622x6 (facts : InsiderHearing)
  | ca1750 (facts : RegionalBoard)
  | ca1752 (facts : RegionalBoard)
  | ca1753x1 (facts : RegionalBoard)
  | ca1754 (facts : RegionalBoard)
  | ca1755x1 (facts : RegionalBoard)
  deriving Repr, ToJson, FromJson

def staffingAppealsPlan : StaffingAppealsQuestion → Plan RegionalEffect
  | .ca1622x1 x => localTermRows "1622.1" x
  | .ca1622x2 x => localTermRows "1622.2" x
  | .ca1623 x => localTermRows "1623" x
  | .ca1624 x => boardNominationRows "1624" x
  | .ca1624x1 x => boardNominationRows "1624.1" x
  | .ca1624x05 x => boardNominationRows "1624.05" x
  | .ca1624x01 x => trainingMemberRows "1624.01" x
  | .ca1624x02 x => trainingMemberRows "1624.02" x
  | .ca1612x7 x => insiderRows "1612.7" x
  | .ca1622x6 x => insiderRows "1622.6" x
  | .ca1750 x => jointBoardRows "1750" x
  | .ca1752 x => jointBoardRows "1752" x
  | .ca1753x1 x => jointBoardRows "1753.1" x
  | .ca1754 x => jointBoardRows "1754" x
  | .ca1755x1 x => jointBoardRows "1755.1" x

abbrev staffingAppealsRule := readPlan staffingAppealsPlan
theorem staffingAppeals_cases (key : String) (x : StaffingAppealsQuestion) (v : Judgments RegionalEffect) :
    resolve (staffingAppealsRule key) x = some v ↔ permits (staffingAppealsRule key) x v :=
  prescribed_effect _ _ _

inductive AppealReferralsQuestion where
  | ca1637 (facts : OfficerDocket)
  | ca1640x1 (facts : OfficerDocket)
  | ca1641x1 (facts : OfficerDocket)
  | ca1641x5 (facts : OfficerDocket)
  | ca1642 (facts : UnitMiningAppeal)
  | ca1643 (facts : UnitMiningAppeal)
  | ca1645 (facts : UnitMiningAppeal)
  | ca1646 (facts : RollSummation)
  | ca1817 (facts : Nat × List (Nat × Nat))
  | ca1840 (facts : MunicipalReview)
  | ca2131 (facts : DistrictTaxBase)
  | ca2132 (facts : DistrictTaxBase)
  | ca2133 (facts : DistrictTaxBase)
  deriving Repr, ToJson, FromJson

def appealReferralsPlan : AppealReferralsQuestion → Plan RegionalEffect
  | .ca1637 x => appealedOfficerRows "1637" x
  | .ca1640x1 x => appealedOfficerRows "1640.1" x
  | .ca1641x1 x => appealedOfficerRows "1641.1" x
  | .ca1641x5 x => appealedOfficerRows "1641.5" x
  | .ca1642 x => miningAppealRows "1642" x
  | .ca1643 x => miningAppealRows "1643" x
  | .ca1645 x => miningAppealRows "1645" x
  | .ca1646 x => rollSummationRows "1646" x
  | .ca1817 x => studiesRows "1817" x
  | .ca1840 x => municipalReviewRows "1840" x
  | .ca2131 x => jointRevenueRows "2131" x
  | .ca2132 x => jointRevenueRows "2132" x
  | .ca2133 x => jointRevenueRows "2133" x

abbrev appealReferralsRule := readPlan appealReferralsPlan
theorem appealReferrals_cases (key : String) (x : AppealReferralsQuestion) (v : Judgments RegionalEffect) :
    resolve (appealReferralsRule key) x = some v ↔ permits (appealReferralsRule key) x v :=
  prescribed_effect _ _ _

inductive CountyProfessionalsQuestion where
  | ca670 (facts : AppraisalStaff)
  | ca671 (facts : AppraisalStaff)
  | ca672 (facts : AppraisalStaff)
  | ca674 (facts : AppraisalStaff)
  | ca675 (facts : AppraisalStaff)
  | ca676 (facts : AppraisalStaff)
  | ca1717x1 (facts : AppraisalStaff)
  | ca681 (facts : AppraisalContract)
  deriving Repr, ToJson, FromJson

def countyProfessionalsPlan : CountyProfessionalsQuestion → Plan RegionalEffect
  | .ca670 x => credentialsRows "670" x
  | .ca671 x => credentialsRows "671" x
  | .ca672 x => credentialsRows "672" x
  | .ca674 x => credentialsRows "674" x
  | .ca675 x => credentialsRows "675" x
  | .ca676 x => credentialsRows "676" x
  | .ca1717x1 x => credentialsRows "1717.1" x
  | .ca681 x => appraisalContractRows "681" x

abbrev countyProfessionalsRule := readPlan countyProfessionalsPlan
theorem countyProfessionals_cases (key : String) (x : CountyProfessionalsQuestion) (v : Judgments RegionalEffect) :
    resolve (countyProfessionalsRule key) x = some v ↔ permits (countyProfessionalsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
