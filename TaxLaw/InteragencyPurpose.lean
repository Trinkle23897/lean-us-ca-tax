import TaxLaw.DonorRegistry
namespace TaxLaw.DataSharing
open SourceReading Procedure Merchants Lean
def outreach (year : Nat) (received requested permittedPrograms nonfilingOrClaimed federal : Bool) :=
 year ≥ 2020 && year < 2026 && received && requested && permittedPrograms && nonfilingOrClaimed && !federal
theorem not_federal (y : Nat) (a b c d : Bool) : outreach y a b c d true=false := by simp [outreach]
def stimulus (vendor : Bool) (year : Nat) (program : String) (necessary contract : Bool) :=
  year<2027 && necessary &&
   (if vendor then program=="8161" && contract else ["8150","8150.2","8161"].contains program)
def paymentRule (vendor : Bool) :=
 direct (fun q : Nat × String × Bool × Bool =>
   let (disclosureYear,program,properRecipientAndNecessary,existing8163) := q
   stimulus vendor disclosureYear program properRecipientAndNecessary existing8163)
   (fun q => ("Optional payment-related disclosure only. Section 19542 applies.",q.2.1))
theorem ended (y : Nat) (k : 2027≤y) (vendor : Bool) (p : String) (needed signed : Bool) :
   stimulus vendor y p needed signed = false := by simp [stimulus,Nat.not_lt.mpr k]
def availableYear (current records : Nat) := records==current || records+1==current
def employment : Article "CA:19551.2" :=
  ⟨direct (fun x : Bool × Bool × Bool => x.1 && x.2.1 && x.2.2)
    (fun (_necessaryAndRequestedEDDUnemployment,_agreementOrInterface,_necessaryIncomeVerification) =>
     "FTB shall disclose records.")⟩
def antiPoverty : Article "CA:19551.3" :=
  ⟨direct (fun q : Nat × Bool × Bool × Bool × Bool × Bool =>
    let (year,received,agenciesRequest,authorizedOutreach,statusOnly,federal) := q
    outreach year received agenciesRequest authorizedOutreach statusOnly federal)
    (fun _ => "May disclose status to designated departments. Confidential. Annual January 1 results due on receipt.")⟩
def fosterCredit : Article "CA:19551.4" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
    (fun (_socialServicesByAgreementOrInterface,_necessaryFor170522) => "Optional disclosure protected by Section 19542.")⟩
def hope : Article "CA:19551.6" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && q.2.1 && q.2.2)
      (fun (_treasurerSuppliedForThisIndividual,_recordsAvailable,_authorizedMethodAndHOPEpurpose) =>
        "FTB supplies federal AGI as reported.")⟩
def assistance : Article "CA:19553" :=
  ⟨direct (fun q : Bool × Nat × Nat => q.1 && availableYear q.2.1 q.2.2)
   (fun (_specifiedDirectorRequesterSubjectAndPurpose,_,_) => "Inspection or permitted information. Mail notice to subject upon request by agency.")⟩
def unclaimed : Article "CA:19554" :=
  ⟨direct (fun q : Bool × Bool => q.1 || q.2)
    (fun (_necessaryLocationOfOwner,_specifiedAnnualBusinessDataForCompliance) => "Optional limited Controller disclosure. No other use.")⟩
def controller : Article "CA:19554.1" :=
  ⟨paymentRule false⟩
def distributor : Article "CA:19554.2" :=
  ⟨paymentRule true⟩
def socialServices : Article "CA:19555" :=
  ⟨direct (fun x : Bool × Bool => x.1 && x.2)
    (fun (_divisionNineApplicantOrRecipient,_budgetFunded) =>
      "Departments supply names and numbers. FTB may return specified unearned income data and must return all received information.")⟩
def personnel : Article "CA:19556" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && q.2.1 && q.2.2)
    (fun (_listedRecipient,_employeeRightsProceedingOrPreparationOnly,_ftbFindsPotentialRelevanceAndMateriality) =>
       "Limited discretionary disclosure. Criminal and civil liability rules on unauthorized onward disclosure.")⟩
def aid : Article "CA:19557" :=
  ⟨direct (fun x : Bool × Bool => x.1 && x.2)
    (fun (_listedStudentAidSubject,_validSignedAuthority) =>
      "Commission may inform Board annually. After receipt Board may provide limited student aid return information.")⟩
def pensionRecords : Article "CA:19558" :=
  ⟨direct (fun x : Bool × Bool => x.1 && x.2)
    (fun (_calpers,_unclaimedBenefitOrAnnualStatement) =>
      "May provide location or identifying information. Further uses limited. Early retiree program expired by 2025.")⟩
end TaxLaw.DataSharing
