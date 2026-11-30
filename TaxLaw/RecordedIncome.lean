import TaxLaw.SingleRuleBinding
import TaxLaw.ApportionMethod
import TaxLaw.BoardPowers
import TaxLaw.DwellingRelief
import TaxLaw.EducationFunds
import TaxLaw.ExemptKinds
import TaxLaw.GivingRules
import TaxLaw.IncomeDisbursements
import TaxLaw.IncomeProcedurePeriod
import TaxLaw.Installment
import TaxLaw.OtherExchanges
import TaxLaw.PastCounty
import TaxLaw.RetirementState
import TaxLaw.Revivor
import TaxLaw.SmallCorporation
import TaxLaw.StatePayment
import TaxLaw.Stewardship
import TaxLaw.SupplyAccounts
import TaxLaw.UsefulLife

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedIncomeQuestion where
  | defaultCertificateCA23305d («noticeAndDefaultCertified» : Bool)
  | partsCA19501 («partCode» : String)
  | officesCA19502 («establishingDistrictOrOffice» : Bool)
  | boardStaffCA19505 («deemedNecessary» : Bool)
  | temporaryCA19507 («temporaryBranchEmployee» : Bool) («eligible» : Bool) («residentOfOfficeDistrict» : Bool)
  | travelExpensesCA19508 («reasonableNecessaryOfficialExpenses» : Bool) («amount» : Nat)
  | faithfulStaffCA19509 («designated» : Bool)
  | staffOathCA19511 («boardOrDesignee» : Bool)
  | claimsToEDDCA19519 («allowedUnderNamedSections» : Bool)
  | boardRewardCA19525 («underreportingIdentified» : Bool) («agencyEmployeeOrContractor» : Bool) («collected» : Nat)
  | retentionCA19530 («ordinaryReturn» : Bool) («due» : Date) («today» : Date) («boardDisposalOrder» : Bool)
  | marriedLineCA19583 («requiredMarriedForm» : Bool)
  | mailedFormsCA19584 («annualPersonalPacketMailed» : Bool)
  | reimburseCA19592 («feeUnderArticle» : Nat)
  | transmitCA19601 («receipts» : Nat)
  | warrantsCA19603 («undelivered» : Bool)
  | independentCA19801 («otherStateOfficerOrAgencyDetermination» : Bool)
  | excludeCA23808 («n» : Nat)
  | barredOrgCA24357_5 («is4948c4» : Bool)
  | retainedLifeRuleCA17567 («b» : Bool)
  | livestockCA24661_5 («election451g3» : Bool)
  | retainedForFirmCA24670 («b» : Bool)
  | compactCA25138 («provision» : Nat)
  | actNameCA25139 («provision» : Nat)
  | publicBankCA23701aa («qualifies57600» : Bool)
  | instrumentalityIncomeCA23711_5 («scholarShareItself» : Bool)
  | noFundingTaxCA17509 («x» : String)
  | outreach86CA189 («eligibleCounty» : Bool)
  | payeeCA19005 («electronic» : Bool)
  | consequencesCA19010 («collectionOverride» : Bool)
  | identifyMilitaryCA205_6 («written» : Bool)
  | oldVehicleCA17256 («amountUnder179A» : Nat)
  | alaskaCA24355_3 («qualifies168i16» : Bool)
  | rentToOwnCA24355_4 («qualifies168i14» : Bool)
  | disasterCA17279_6 («paidUnder198A» : Nat)
  | no844CA18037_5 («isPL109280s844» : Bool)
  deriving Repr, ToJson, FromJson

def recordedIncomePlan : RecordedIncomeQuestion → Plan Finding
  | .defaultCertificateCA23305d a0 =>
    let d : SourceReading.Decision String := CompanyLife.defaultCertificate.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"23305d",[[computed d]]⟩
  | .partsCA19501 a0 =>
    let d : SourceReading.Decision String := TaxableYear.parts.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19501",[[computed d]]⟩
  | .officesCA19502 a0 =>
    let d : SourceReading.Decision String := TaxableYear.offices.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19502",[[computed d]]⟩
  | .boardStaffCA19505 a0 =>
    let d : SourceReading.Decision String := TaxableYear.boardStaff.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19505",[[computed d]]⟩
  | .temporaryCA19507 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := TaxableYear.temporary.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"19507",[[predicate d]]⟩
  | .travelExpensesCA19508 a0 a1 =>
    let d : SourceReading.Decision Nat := TaxableYear.travelExpenses.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"19508",[[computed d]]⟩
  | .faithfulStaffCA19509 a0 =>
    let d : SourceReading.Decision String := TaxableYear.faithfulStaff.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19509",[[computed d]]⟩
  | .staffOathCA19511 a0 =>
    let d : SourceReading.Decision String := TaxableYear.staffOath.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19511",[[computed d]]⟩
  | .claimsToEDDCA19519 a0 =>
    let d : SourceReading.Decision String := TaxableYear.claimsToEDD.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19519",[[computed d]]⟩
  | .boardRewardCA19525 a0 a1 a2 =>
    let d : SourceReading.Decision (String × Nat × Nat) := TaxableYear.boardReward.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"19525",[[computed d]]⟩
  | .retentionCA19530 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := TaxableYear.retention.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"19530",[[predicate d]]⟩
  | .marriedLineCA19583 a0 =>
    let d : SourceReading.Decision String := TaxableYear.marriedLine.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19583",[[computed d]]⟩
  | .mailedFormsCA19584 a0 =>
    let d : SourceReading.Decision String := TaxableYear.mailedForms.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19584",[[computed d]]⟩
  | .reimburseCA19592 a0 =>
    let d : SourceReading.Decision (String × Nat) := TaxableYear.reimburse.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19592",[[computed d]]⟩
  | .transmitCA19601 a0 =>
    let d : SourceReading.Decision (String × Nat) := TaxableYear.transmit.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19601",[[computed d]]⟩
  | .warrantsCA19603 a0 =>
    let d : SourceReading.Decision String := TaxableYear.warrants.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19603",[[computed d]]⟩
  | .independentCA19801 a0 =>
    let d : SourceReading.Decision String := TaxableYear.independent.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19801",[[computed d]]⟩
  | .excludeCA23808 a0 =>
    let d : SourceReading.Decision Bool := SmallFirm.exclude.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"23808",[[computed d]]⟩
  | .barredOrgCA24357_5 a0 =>
    let d : SourceReading.Decision Nat := Charity.barredOrg.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"24357.5",[[computed d]]⟩
  | .retainedLifeRuleCA17567 a0 =>
    let d : SourceReading.Decision String := Accounts.retainedLifeRule.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"17567",[[computed d]]⟩
  | .livestockCA24661_5 a0 =>
    let d : SourceReading.Decision String := Accounts.livestock.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"24661.5",[[computed d]]⟩
  | .retainedForFirmCA24670 a0 =>
    let d : SourceReading.Decision String := Accounts.retainedForFirm.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"24670",[[computed d]]⟩
  | .compactCA25138 a0 =>
    let d : SourceReading.Decision String := Multistate.compact.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"25138",[[computed d]]⟩
  | .actNameCA25139 a0 =>
    let d : SourceReading.Decision String := Multistate.actName.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"25139",[[computed d]]⟩
  | .publicBankCA23701aa a0 =>
    let d : SourceReading.Decision String := TaxExempt.publicBank.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"23701aa",[[computed d]]⟩
  | .instrumentalityIncomeCA23711_5 a0 =>
    let d : SourceReading.Decision String := TaxExempt.instrumentalityIncome.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"23711.5",[[computed d]]⟩
  | .noFundingTaxCA17509 a0 =>
    let d : SourceReading.Decision Bool := Pension.noFundingTax.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"17509",[[computed d]]⟩
  | .outreach86CA189 a0 =>
    let d : SourceReading.Decision String := Weather.outreach86.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"189",[[computed d]]⟩
  | .payeeCA19005 a0 =>
    let d : SourceReading.Decision (String × String) := Additions.payee.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19005",[[computed d]]⟩
  | .consequencesCA19010 a0 =>
    let d : SourceReading.Decision String := Additions.consequences.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"19010",[[computed d]]⟩
  | .identifyMilitaryCA205_6 a0 =>
    let d : SourceReading.Decision String := Relief.identifyMilitary.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"205.6",[[computed d]]⟩
  | .oldVehicleCA17256 a0 =>
    let d : SourceReading.Decision Nat := Machine.oldVehicle.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"17256",[[computed d]]⟩
  | .alaskaCA24355_3 a0 =>
    let d : SourceReading.Decision Nat := Machine.alaska.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"24355.3",[[computed d]]⟩
  | .rentToOwnCA24355_4 a0 =>
    let d : SourceReading.Decision Nat := Machine.rentToOwn.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"24355.4",[[computed d]]⟩
  | .disasterCA17279_6 a0 =>
    let d : SourceReading.Decision Nat := Improvement.disaster.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"17279.6",[[computed d]]⟩
  | .no844CA18037_5 a0 =>
    let d : SourceReading.Decision Bool := Disposition.no844.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"18037.5",[[computed d]]⟩

def recordedIncomeRule := readPlan recordedIncomePlan
theorem recordedIncome_cases (k : String) (x : RecordedIncomeQuestion) (v : Judgments Finding) :
    resolve (recordedIncomeRule k) x = some v ↔ permits (recordedIncomeRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
