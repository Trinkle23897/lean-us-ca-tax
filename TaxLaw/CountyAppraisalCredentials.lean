import TaxLaw.LocalAppraiser
import TaxLaw.LocalAppealWindows
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure AppraisalStaff where
  commission : Bool
  stateOrCountyEmployee : Bool
  assessorOrAssessorOffice : Bool
  holdsAssessorOffice : Bool
  electedOfficial : Bool
  assessorRecommendedCountyAdopted : Bool
  validAppraiserOrAdvanced : Bool
  validAnalyst : Bool
  accountingDegreeLicenseOrPublicExamination : Bool
  examPassed : Bool
  competencyDemonstrated : Bool
  meritExamPassedApprovedScope : Bool
  certificateDenied : Bool
  homeownerOnly : Bool
  certifiedYears : Nat
  advancedCourse : Bool
  advancedExam : Bool
  approvedProfessionalDesignation : Bool
  coursework : CountyMarket.Coursework
  filedBoeInterests : Bool
  fairPracticesAnnualRequired : Bool
  duplicateFiled : Bool
  temporaryMonths : Nat
  newEmployee : Bool
  examinationEligibleOrCompetent : Bool
  renewal : Bool
  deriving Repr, ToJson, FromJson
def advancedAppealsTraining (analyst : Bool) (x : AppraisalStaff) :=
  x.certifiedYears≥3 && (x.advancedCourse || x.advancedExam || (!analyst && x.approvedProfessionalDesignation))
def credentialsRows (src : String) (x : AppraisalStaff) : Plan RegionalEffect :=
  let exception := x.electedOfficial && !x.holdsAssessorOffice
  let covered := (x.commission || x.stateOrCountyEmployee || x.holdsAssessorOffice) && !exception
  let adopted := x.assessorRecommendedCountyAdopted
  let office := adopted && (x.assessorOrAssessorOffice || x.holdsAssessorOffice)
  let valid := x.validAppraiserOrAdvanced
  let exam := x.examPassed && x.competencyDemonstrated
  let ok := CountyMarket.disclosed x.filedBoeInterests x.fairPracticesAnnualRequired x.duplicateFiled
  let temp := CountyMarket.provisional false
    (x.newEmployee && (x.examinationEligibleOrCompetent || x.holdsAssessorOffice)) false x.renewal x.temporaryMonths
  let review := regionalRow x.certificateDenied "Certificate denial review under Administrative Procedure Act."
  match src with
  | "670" => ⟨src,[regionalRow (covered && !valid) "Cannot exercise appraisal authority without valid BOE certificate.",
      regionalRow true "BOE examination with five assessors chosen by California Assessors' Association. May contract with Personnel Board." ++
        parcelTest exam ++ review,
      regionalRow x.meritExamPassedApprovedScope "Approved civil service or merit examination suffices.",
      regionalRow (covered && !x.accountingDegreeLicenseOrPublicExamination && !x.holdsAssessorOffice)
        "Ineligible for auditor or auditor-appraiser functions under 469 or Government Code 15624.",
      regionalRow exception "Exempt elected official.",regionalRow true "Counties and applicants pay nothing for examination, certification or BOE training."]⟩
  | "674" =>
    let barred := CountyMarket.needed office true false false valid && !x.validAnalyst
    ⟨src,[regionalRow barred "Cannot decide ownership change.",
      regionalRow (barred && !x.homeownerOnly) "Cannot decide other exemptions.",
      regionalRow adopted "BOE examination with five assessors chosen by California Assessors' Association. May contract with Human Resources." ++
        parcelTest (adopted && exam) ++ review,regionalRow (office && valid) "Appraiser exempt.",
      regionalRow adopted "Counties and applicants pay nothing for examination, certification or BOE training."]⟩
  | "672" | "676" =>
    let active := src == "672" || adopted
    ⟨src,[regionalRow active (if src == "672" then "Disclose interests in any corporation at certification and annually."
      else "Disclose interests in any legal entity at certification and annually.") ++ parcelTest (active && ok),
      regionalRow (active && x.fairPracticesAnnualRequired && x.duplicateFiled) "Required FPPC filing duplicate suffices."]⟩
  | "1717.1" => ⟨src,[regionalRow x.commission "Apply appraiser qualifications, training and temporary certificate rules." ++
      regionalRow (x.commission && temp) "Eligible for temporary certification.",
      regionalRow x.commission "Upon employment disclose corporate interests to BOE under 672." ++ parcelTest (x.commission && ok)]⟩
  | _ =>
    let analyst := src == "675"
    let active := !analyst || adopted
    let course := x.coursework
    let retain := fun advanced =>
      let b := active && course.advanced == advanced
      [regionalRow b (if advanced then "At least 12 hours annually." else "At least 24 approved hours annually.") ++
        parcelTest (b && CountyMarket.deficit course == 0),
       regionalRow b (if advanced then "Excess carried for two years." else "Excess carried for three years."),
       regionalRow (b && CountyMarket.deficit course>0) "Grounds for revocation by APA proceedings.",
       regionalRow b "Include new case law, statutes and administrative rules."]
    ⟨src,retain false ++
      [regionalRow (active && advancedAppealsTraining analyst x) "BOE issues advanced certificate.",
       parcelTest (active && x.advancedCourse),parcelTest (active && x.advancedExam)] ++
      (if analyst then [] else [parcelTest x.approvedProfessionalDesignation]) ++
      [regionalRow active "BOE prescribes course and examination with five association-selected assessors."] ++ retain true⟩
def certifiedEmployee : AppraisalStaff :=
  ⟨true,true,true,false,false,true,true,false,true,true,true,false,false,false,3,false,false,true,
   ⟨false,17,[0,0,7,15]⟩,false,true,true,12,true,true,false⟩
theorem designation_only_for_appraiser :
    advancedAppealsTraining false certifiedEmployee = true ∧
    advancedAppealsTraining true certifiedEmployee = false ∧
    CountyMarket.deficit certifiedEmployee.coursework = 0 := by decide

structure AppraisalContract where
  outsideGovernment : Bool
  bids : Nat
  fixedOrHourlyCapped : Bool
  boardPrescribedTerms : Bool
  additionalRecordsNeeded : Bool
  assessorAuthorizedWriting : Bool
  nonpartyCountyRequest : Bool
  concluded : Option Date
  purgeAndReturn : Option Date
  writtenDeclaration : Option Date
  deriving Repr, ToJson, FromJson
def appraisalContractRows (src : String) (x : AppraisalContract) : Plan RegionalEffect :=
  let b := x.outsideGovernment
  let endDate := x.concluded
  let closed := b && endDate.isSome
  let timely := fun (event : Option Date) => closed && endDate.any (fun e => event.any (DefaultSale.noticeWindow 0 90 e))
  ⟨src,[parcelTest (b && x.bids≥2 && x.fixedOrHourlyCapped),
    regionalRow b "Protect confidential records under 408, 451, 481 and appraiser law.",
    regionalRow b "Assessor requests records." ++ regionalRow (b && x.additionalRecordsNeeded && x.assessorAuthorizedWriting)
      "Contractor may request additional records.",
    regionalRow (b && x.nonpartyCountyRequest) "No contractor disclosure. Assessor may transmit under 408(b).",
    regionalRow closed "No retention including derived information." ++ deadlineOptionRow closed (endDate.map (California.Statute.plusDays 90)),
    regionalRow closed "Purge and return all copies and electronic records." ++ parcelTest (timely x.purgeAndReturn),
    regionalRow closed "Declare compliance in writing to assessor." ++ parcelTest (timely x.writtenDeclaration),
    parcelTest (b && x.boardPrescribedTerms),regionalRow b "Contractor under this section."]⟩
end TaxLaw.StateProcedureLaw
