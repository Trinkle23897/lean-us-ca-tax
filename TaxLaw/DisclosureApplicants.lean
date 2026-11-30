import TaxLaw.VoluntaryDisclosure
import TaxLaw.AmnestyApplications
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
inductive DisclosingEntity where
  | corporation23038 | sCorporation23800 | llc17941d | trust
  | partnership17008 | limited17935d | limitedLiability17948 | other
  deriving Repr, ToJson, FromJson, DecidableEq
inductive ApplicantInterest where
  | entity | sShareholder | llcMember | contingentBeneficiary | fixedBeneficiary | partner | other
  deriving Repr, ToJson, FromJson, DecidableEq
inductive InterestHolder where
  | individual | corporation | llc | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure EntityActivity where
  kind : DisclosingEntity
  entityOrPredecessorEverFiled : Bool
  entityOrPredecessorFTBInquiry : Bool
  voluntaryBeforeUnilateralContact : Bool
  prescribedApplicationFiled : Bool
  fullAccurateSixYearActivities : Bool
  organizedUnderCaliforniaLaw : Bool
  qualifiedOrRegisteredSecretary : Bool
  staffedPermanentCaliforniaFacility : Bool
  onlyContractStoragePublicWarehouse : Bool
  everTrustAdministrationInState : Bool
  localAdministrationInconsequential : Bool
  deriving Repr, ToJson, FromJson
def disclosureType (p : EntityActivity) : Disputes.Candidate :=
  match p.kind with
  | .corporation23038 | .sCorporation23800 => .corporation
  | .llc17941d => .llc
  | .trust => .trust
  | .partnership17008 | .limited17935d | .limitedLiability17948 => .qualifiedPartnership
  | .other => .other
def activityHistory (p : EntityActivity) : Disputes.Prior :=
  ⟨disclosureType p,p.entityOrPredecessorEverFiled || p.entityOrPredecessorFTBInquiry,
   p.voluntaryBeforeUnilateralContact && p.prescribedApplicationFiled && p.fullAccurateSixYearActivities,
   p.organizedUnderCaliforniaLaw || p.qualifiedOrRegisteredSecretary,
   p.staffedPermanentCaliforniaFacility && !p.onlyContractStoragePublicWarehouse,
   p.everTrustAdministrationInState && !p.localAdministrationInconsequential⟩
structure ApplicantProfile where
  activity : EntityActivity
  role : ApplicantInterest
  holder : InterestHolder
  nonresidentOnSigning : Bool
  nonresidentAllSixPrecedingYears : Bool
  corporateOrLLCHolderOrganizedInState : Bool
  corporateOrLLCHolderQualifiedOrRegistered : Bool
  allHolderMaterialFactsDisclosedOnEntityApplication : Bool
  signedByAuthorizedFTBPerson : Option Date
  entered : Date
  queriedYearStart : Date
  queriedYearEnd : Date
  queriedYearResidentAndRequiredToFile : Bool
  itemIncomeFromApplyingEntity : Bool
  itemIncomeFromCalifornia : Bool
  distributionToBeneficiaryThisYear : Bool
  deriving Repr, ToJson, FromJson
def individualOwner (x : ApplicantProfile) := x.holder == .individual && x.nonresidentOnSigning
def entityOwner (x : ApplicantProfile) :=
  (x.holder == .corporation || x.holder == .llc) &&
    !x.corporateOrLLCHolderOrganizedInState && !x.corporateOrLLCHolderQualifiedOrRegistered
def qualifiedTrustApplication (p : EntityActivity) := p.kind == .trust && !(activityHistory p).everMaterialTrustAdministrationInState
def hasTrustInterest (x : ApplicantProfile) := [.contingentBeneficiary,.fixedBeneficiary].contains x.role
def eligibleApplicant (x : ApplicantProfile) : Bool :=
  let p := x.activity
  let connected := p.prescribedApplicationFiled && x.allHolderMaterialFactsDisclosedOnEntityApplication
  match x.role with
  | .entity => Disputes.admitted (activityHistory p)
  | .sShareholder => connected && individualOwner x && p.kind == DisclosingEntity.sCorporation23800
  | .llcMember => connected && (individualOwner x || entityOwner x) && p.kind == DisclosingEntity.llc17941d
  | .fixedBeneficiary | .contingentBeneficiary =>
    connected && individualOwner x && x.nonresidentAllSixPrecedingYears && qualifiedTrustApplication p
  | .partner => connected && individualOwner x && disclosureType p == Disputes.Candidate.qualifiedPartnership
  | .other => false
def recentWaivableSource (x : ApplicantProfile) :=
  eligibleApplicant x && match x.role with
  | .entity => true
  | .fixedBeneficiary | .contingentBeneficiary => x.itemIncomeFromApplyingEntity
  | .sShareholder | .llcMember | .partner =>
    x.holder != .individual ||
      (!x.queriedYearResidentAndRequiredToFile && x.itemIncomeFromApplyingEntity && x.itemIncomeFromCalifornia)
  | .other => false
def modernAgreement (x : ApplicantProfile) := x.entered.valid && x.entered.year ≥ 2018
def transitionAtSigning (x : ApplicantProfile) (since : Nat) :=
  [clause (x.entered.valid && x.entered.year ≥ since) False
    (Effect.instruction "Agreement within this amendment's date range.")]
def disclosureProfileRows (src : String) (x : ApplicantProfile) : Plan Effect :=
  let entity := x.activity
  let history := activityHistory entity
  let row := directRow
  let prior := Disputes.admitted history
  let able := modernAgreement x && eligibleApplicant x
  let applied := entity.prescribedApplicationFiled && x.allHolderMaterialFactsDisclosedOnEntityApplication
  let shareholder := x.role == .sShareholder
  let member := x.role == .llcMember
  let beneficiary := hasTrustInterest x
  let partner := x.role == .partner
  let company := member && (x.holder == .corporation || x.holder == .llc)
  let individual := fun (rel : Bool) => row (rel && individualOwner x) "Individual nonresident on signing."
  let restricted := fun (rel : Bool) => row (rel && able && !recentWaivableSource x)
    "Item or year excluded from discretionary section 19191(d)(1)(B) relief."
  ⟨src,[
    row able "Qualified applicant under this article." ++
      [clause (!modernAgreement x) False (.review "Use the version governing the agreement date.")],
    row (modernAgreement x && prior) "Qualified entity.",
    row (history.category != .other && (entity.kind != .trust || qualifiedTrustApplication entity)) "Covered entity type.",
    row (!entity.entityOrPredecessorEverFiled) "No covered prior returns including predecessors.",
    row (!entity.entityOrPredecessorFTBInquiry) "No FTB inquiry including predecessors.",
    row history.voluntaryBeforeUnilateralContactCompleteSixYearsApprovedForm "Voluntary application and full six-year statement.",
    row (history.californiaOrganizedOrRegistered || history.permanentStaffedFacilityOutsidePublicWarehouseException) "Excluded entity.",
    row entity.organizedUnderCaliforniaLaw "Organized under state law.",
    row entity.qualifiedOrRegisteredSecretary "Qualified or registered with Secretary of State.",
    row history.permanentStaffedFacilityOutsidePublicWarehouseException "Staffed permanent in-state facility.",
    row entity.onlyContractStoragePublicWarehouse "Mere public warehouse contract storage excluded.",
    row (shareholder && able) "Qualified shareholder.",individual shareholder,
    row (shareholder && entity.kind == .sCorporation23800 && applied) "S corporation application with shareholder facts.",
    restricted shareholder,row (member && able) "Qualified member.",individual member,
    row (company && entityOwner x) "Eligible corporate or LLC member.",
    row (company && x.corporateOrLLCHolderOrganizedInState) "Member organized here excluded.",
    row (company && x.corporateOrLLCHolderQualifiedOrRegistered) "Authorized or registered member excluded.",
    row (member && entity.kind == .llc17941d && applied) "LLC application with member facts.",
    restricted (member && x.holder == .individual),
    row (qualifiedTrustApplication entity) "Qualified trust. Disregard inconsequential in-state administration.",
    row (beneficiary && able) "Qualified beneficiary.",
    row (beneficiary && individualOwner x && x.nonresidentAllSixPrecedingYears) "Required nonresidence throughout.",
    row beneficiary (if x.role == .fixedBeneficiary || x.distributionToBeneficiaryThisYear then
      "Noncontingent trust interest in this year." else "Contingent trust interest."),
    row (beneficiary && qualifiedTrustApplication entity && applied) "Qualified trust application with beneficiary facts.",
    restricted beneficiary,row (partner && able) "Qualified partner.",individual partner,
    row (partner && history.category == .qualifiedPartnership && applied) "Qualified partnership application with partner facts.",
    restricted partner,row (history.category == .qualifiedPartnership) "Section 17008, 17935(d) or 17948 partnership.",
    [clause (x.signedByAuthorizedFTBPerson.any Date.valid) False (.deadline (x.signedByAuthorizedFTBPerson.getD x.entered))],
    row (x.queriedYearStart.valid && x.queriedYearStart.year ≥ 1997) "1996 amendment within date range.",
    transitionAtSigning x 2002,transitionAtSigning x 2005,transitionAtSigning x 2018]⟩
def warehouseAgreementEntity : EntityActivity :=
  ⟨.llc17941d,false,false,true,true,true,false,false,true,true,false,false⟩
def warehouseMember : ApplicantProfile :=
  ⟨warehouseAgreementEntity,.llcMember,.individual,true,false,false,false,true,some ⟨2026,4,28⟩,
    ⟨2026,4,28⟩,⟨2025,1,1⟩,⟨2025,12,31⟩,true,true,true,false⟩
theorem source_restriction_preserves_entity_and_qualification :
    let q := warehouseMember
    eligibleApplicant q ∧ !recentWaivableSource q ∧ recentWaivableSource {q with holder := .corporation} ∧
    eligibleApplicant {q with role := .entity} ∧
    !eligibleApplicant {q with role := .entity, activity := {q.activity with onlyContractStoragePublicWarehouse := false}} :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
