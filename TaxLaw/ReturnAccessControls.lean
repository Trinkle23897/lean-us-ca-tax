import TaxLaw.MarketEntries
import TaxLaw.ReturnConfidentiality
import TaxLaw.TaxDelivery
import TaxLaw.PublicInspectionClocks

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
open California.Statute (plusDays)
inductive ReleasePurpose where
  | none | consent | stateTax | stateAudit | stateRecovery | stateSignature | interest | separatedJoint | trustPenalty | affectedMisconduct | committees | jointChief | resolvedCommittee | committeeDelegate | concerns | president | appointment | treasury | justice | taxProceeding | payor | board | criminalOrder | missingChild | agencyCrime | crimeLead | imminentDanger | imminentFlight | securityLead | preparingOrder | evidence | fugitive | securityAgency | intelligence | securityOrder | specialOrder | treasuryAudit | safeguardsAudit | programAudit | census | commerce | competition | treasuryStatistics | agriculture | budgetOffice | compromise | lien | correction | convention | preparer | inquiry | fuel | governmentLevy | payment | prison | certifiedDebt | qualifiedContract | whistleblowerAudit | whistleblowerPayment | whistleblowerHelp | whistleblowerStatus | fraudCenter | receivableCheck | socialContribution | laborPlan | rail | erisa | loan | disciplinary | personnel | death | childSupport | meansBenefits | supportWages | statePermits | reduction | personnelBenefit | medicareMatch | medicareRedisclosure | educationRepay | educationReinstate | educationAid | educationAudit | educationShare | educationFurther | customs | cashTransactions | dcPension | archives | healthProgram | drugCoverage | partPremium | exchange | medicareLien | lostRefund | federalClaim | occupational | educationDefault | healthDefault | donorLocator | socialStatement | processing | federalExcise | exciseCollection | wagering | road | officialStateCopy
  deriving Repr, DecidableEq, ToJson, FromJson

inductive AuthorityClass where
  | federal | state | municipal | stateGroup | foreign | tribe | nongovernment | officialFormer
  deriving Repr, DecidableEq, ToJson, FromJson

inductive FileClass where
  | returnForm | reported | thirdParty | identity | address | rulingFile | pricingAgreement | closingAgreement | anonymous
  deriving Repr, DecidableEq, ToJson, FromJson

inductive MaterialRole where
  | none | subject | giftSpouse | child1g | jointFiler | partner | directorDesignee | authorizedOfficer | recordStock | yearS | dissolved | estateFiduciary | estateHeir | trustee | beneficiary | decedentFiduciary | decedentHeir | bankruptcy | receiver | trustee1398 | debtor1398
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ReleaseNexus where
  | none | party | item | transaction | productionOrder
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ProtectedBenefit where
  | none | stateA | medicaid | supplement | statePlan | unemployed | nutrition | supplemental | veteranPension | indemnity | care | compensation | housing
  deriving Repr, DecidableEq, ToJson, FromJson

inductive EducationField where
  | none | identity | status | adjustedGross | exemptions | dependents | missing | earnings | totalTax | credit25A | iraDistribution | iraContribution | exemptInterest | pension | scheduleA | scheduleB | scheduleD | scheduleE | scheduleF | scheduleH | netC
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ExposureAction where
  | returnFiles | madeUnusable | retained | completeDestruction
  deriving Repr, DecidableEq, ToJson, FromJson

structure AccessControls where
  authority : AuthorityClass := .federal
  municipalityCount : Nat := 0
  population : Nat := 0
  allImposeWageOrIncome : Bool := false
  stateAuthorityToAdminister : Bool := false
  treasuryAgreement : Bool := false
  healthRecordsContract : Bool := false
  exceptedIn1993 : Bool := false
  topExecutive : Bool := false
  stateCompelsCopy : Bool := false
  confidentialityLaw : Bool := false
  specificallyStateAuthorized : Bool := false
  agent : Bool := false
  contractMonths : Nat := 0
  contractRequirements : Bool := false
  reviewAgreement : Bool := false
  findingsFiled : Bool := false
  currentYearCertified : Bool := false
  records : Bool := false
  secured : Bool := false
  restrictedAccess : Bool := false
  prescribedSafeguards : Bool := false
  reports : Bool := false
  inProceedingPublicRecord : Bool := false
  disposal : ExposureAction := .returnFiles
  disposalReport : Bool := false
  useCompleted : Bool := false
  deriving Repr,ToJson,FromJson

structure FileInterest where
  role : MaterialRole := .none
  stockBps : Nat := 0
  materialFinding : Bool := false
  stateAppointed : Bool := false
  involuntary : Bool := false
  enteredOrAuthorized : Bool := false
  guardian : Bool := false
  authorizedAttorney : Bool := false
  separated : Bool := false
  assessedCollectible : Bool := false
  caAssessedPayable : Bool := false
  trustFundLiable : Bool := false
  otherPassThroughIdentityList : Bool := false
  deriving Repr,ToJson,FromJson

structure AgencyScope where
  nexus : ReleaseNexus := .none
  directNexus : Bool := false
  referred : Bool := false
  courtOrder : Bool := false
  adverseInvestigation : Bool := false
  grandJury : Bool := false
  investigation : Bool := false
  protectedSession : Bool := false
  writtenConsent : Bool := false
  protectedWhistleblower : Bool := false
  personalSignature : Bool := false
  employeePaidEnough : Bool := false
  executiveException : Bool := false
  notifiedJointCommittee : Bool := false
  totalMembers : Nat := 0
  opposingWithinThirty : Nat := 0
  auditCompleted : Option Date := none
  employeeStatements : Nat := 0
  employerMatching : Bool := false
  benefit : ProtectedBenefit := .none
  wagesOrSelfEmployment : Bool := false
  unearned : Bool := false
  field : EducationField := .none
  studentApproved : Bool := false
  criminalOversight : Bool := false
  inGoodStandingOnPlan : Bool := false
  appealNoPayment : Bool := false
  isPrepared : Bool := false
  isPreparer : Bool := false
  filedElectronically : Bool := false
  fraudConfirmed : Bool := false
  reportingThreat : Bool := false
  lienFiled : Bool := false
  statutoryCertifiedDebt : Bool := false
  deriving Repr,ToJson,FromJson

/-- Single identified release. Official, necessity and scope findings include recipient,
    the complete contents, later uses, statutory authority and prescribed form. -/
structure ReturnAccess where
  purpose : ReleasePurpose
  source : FileClass
  chapter : Nat
  event : Date
  regulationRecipientAndForm : Bool := false
  scopeAndUseConfirmed : Bool := false
  written : Bool := false
  publiclyIdentifiable : Bool := true
  inspecting : Bool := false
  taxpayerSupplied : Bool := false
  onward : Bool := false
  taxpayerPermission : Bool := false
  impairAdministration : Bool := false
  wagering4424 : Bool := false
  copyRequested : Bool := false
  chapter36D : Bool := false
  oversightBoard : Bool := false
  controls : AccessControls := {}
  interest : FileInterest := {}
  agency : AgencyScope := {}
  exposure : Option Proceedings.Exposure := none
  deriving Repr,ToJson,FromJson

def regionalTaxAudience (x : AccessControls) :=
  x.authority == .state ||
    (x.population > 250000 && x.allImposeWageOrIncome && x.treasuryAgreement &&
      (x.authority == .municipal || (x.authority == .stateGroup && x.municipalityCount ≥ 2 &&
         x.stateAuthorityToAdminister)))
def materialRoleAccess (x : FileInterest) : Bool :=
  match x.role with
  | .none => false
  | .recordStock => x.stockBps ≥ 100
  | .dissolved => x.stateAppointed || x.materialFinding
  | .estateHeir | .decedentHeir | .beneficiary | .receiver | .bankruptcy => x.materialFinding
  | .trustee1398 => !x.involuntary || x.enteredOrAuthorized
  | _ => true
def disclosureAgentApproved (x : AccessControls) :=
  !x.agent || (x.contractRequirements && x.reviewAgreement && x.findingsFiled && x.currentYearCertified)
def releaseSafeguards (x : AccessControls) :=
  x.inProceedingPublicRecord || (x.records && x.secured && x.restrictedAccess &&
    x.prescribedSafeguards && x.reports)
def reviewHalfMonths (x : AccessControls) :=
  if x.contractMonths > 0 && x.contractMonths < 36 then x.contractMonths else 72
def agencyAuditAllowed (x : AgencyScope) :=
  x.notifiedJointCommittee && x.totalMembers > 0 && 3*x.opposingWithinThirty < 2*x.totalMembers
def otherPartyFile (x : ReturnAccess) :=
  x.source == .identity || x.source == .address ||
    (x.source != .returnForm && x.source != .reported && !x.taxpayerSupplied)
def accessibleAgencyField (x : ReturnAccess) : Bool :=
  let f := x.agency.field
  match x.purpose with
  | .educationRepay => [EducationField.identity,.status,.adjustedGross,.exemptions,.dependents,.missing].contains f
  | .educationReinstate => [EducationField.identity,.status,.missing,.earnings].contains f
  | .educationAid => f != .none
  | _ => false
def allowedChapter6103 (x : ReturnAccess) :=
  [1,2,6,11,12,21,23,24,31,32,44,51,52].contains x.chapter || (x.chapter == 36 && x.chapter36D)
def taxSectionInterest (p : ReleasePurpose) :=
  [ReleasePurpose.interest,.separatedJoint,.trustPenalty,.affectedMisconduct].contains p
def statisticsPurpose (p : ReleasePurpose) :=
  [ReleasePurpose.census,.commerce,.competition,.treasuryStatistics,.agriculture,.budgetOffice].contains p
def releaseSafetyApplies (p : ReleasePurpose) : Bool :=
  match p with
  | .stateTax | .stateAudit | .stateSignature | .stateRecovery | .justice | .payor
  | .criminalOrder | .missingChild | .agencyCrime | .crimeLead | .imminentDanger | .imminentFlight
  | .securityLead | .preparingOrder | .fugitive | .securityAgency | .intelligence
  | .securityOrder | .specialOrder | .treasuryAudit | .safeguardsAudit | .programAudit
  | .census | .commerce | .competition | .agriculture | .budgetOffice
  | .governmentLevy | .prison | .certifiedDebt | .receivableCheck
  | .socialContribution | .laborPlan | .rail | .erisa | .loan | .death
  | .childSupport | .meansBenefits | .supportWages | .statePermits | .reduction
  | .personnelBenefit | .medicareMatch | .medicareRedisclosure | .educationRepay
  | .educationReinstate | .educationAid | .educationAudit | .customs | .cashTransactions
  | .dcPension | .archives | .healthProgram | .drugCoverage | .partPremium | .exchange
  | .medicareLien | .federalExcise | .exciseCollection | .road => true
  | _ => false
def finalDisposal (x : ReturnAccess) : Bool :=
  let s := x.controls
  if !s.useCompleted then true
  else if x.purpose == .donorLocator then s.disposal == .completeDestruction
  else if !releaseSafetyApplies x.purpose then true
  else if s.disposal == .returnFiles then true
  else
    let localRules := s.authority != .federal && x.purpose != .exchange
    if s.disposal == .retained then !localRules && releaseSafeguards s
    else !localRules || s.disposalReport
def disclosureLogged (x : ReturnAccess) : Bool :=
  if x.source == .anonymous then false else
  match x.purpose with
  | .consent | .interest | .separatedJoint | .trustPenalty | .affectedMisconduct
  | .concerns | .treasury | .taxProceeding | .evidence | .safeguardsAudit
  | .compromise | .lien | .inquiry | .governmentLevy | .payment
  | .socialContribution | .laborPlan | .rail | .personnel | .death
  | .meansBenefits | .supportWages | .statePermits | .reduction | .personnelBenefit
  | .medicareMatch | .medicareRedisclosure | .educationFurther | .customs | .cashTransactions
  | .dcPension | .archives | .healthProgram | .lostRefund | .federalClaim | .occupational
  | .educationDefault | .healthDefault | .donorLocator | .socialStatement | .processing => false
  | .justice => !x.agency.referred
  | _ => true
def disclosureBarI (p : ReleasePurpose) : Bool :=
  match p with
  | .criminalOrder | .missingChild | .agencyCrime | .crimeLead | .securityLead | .preparingOrder
  | .fugitive | .securityAgency | .intelligence | .securityOrder | .specialOrder
  | .treasuryAudit | .safeguardsAudit | .programAudit => true
  | _ => false
def releaseWrittenRequired (p : ReleasePurpose) : Bool :=
  match p with
  | .stateTax | .interest | .separatedJoint | .trustPenalty | .committees | .jointChief
  | .resolvedCommittee | .president | .appointment | .payor | .agencyCrime | .crimeLead
  | .securityLead | .securityAgency | .intelligence | .treasuryAudit | .safeguardsAudit
  | .programAudit | .census | .commerce | .competition | .agriculture | .budgetOffice | .lien
  | .socialContribution | .laborPlan | .rail | .erisa | .loan | .disciplinary | .death
  | .childSupport | .meansBenefits | .supportWages | .reduction | .personnelBenefit
  | .medicareMatch | .educationRepay | .educationReinstate | .educationAid | .customs
  | .cashTransactions | .dcPension | .archives | .drugCoverage | .partPremium | .exchange
  | .medicareLien | .federalClaim | .occupational | .educationDefault | .healthDefault
  | .donorLocator | .socialStatement => true
  | _ => false

def separatedRelease (x : ReturnAccess) (us : Bool) : Bool :=
  let i := x.interest
  let j : TraderRights.Joint := ⟨x.written,i.separated,i.assessedCollectible,i.caAssessedPayable,x.event⟩
  match ((TraderRights.discloseJoint us).run ⟨some true,j⟩ : SourceReading.Decision String) with
  | .effect _ => true
  | _ => false
def routeLimits (x : ReturnAccess) : Bool :=
  let s := x.controls
  let i := x.interest
  let a := x.agency
  let federal := s.authority == .federal
  let info := x.source != .returnForm
  let state := s.authority == .state
  let jointSession := !x.publiclyIdentifiable || a.protectedSession || a.writtenConsent
  match x.purpose with
  | .none => false
  | .consent => x.taxpayerPermission && !(info && x.impairAdministration)
  | .stateTax => regionalTaxAudience s && allowedChapter6103 x && !s.topExecutive &&
      (!state || s.healthRecordsContract || s.exceptedIn1993) && !(info && a.adverseInvestigation)
  | .stateAudit => state && x.onward
  | .stateRecovery => (state || s.authority == .municipal) && info
  | .stateSignature => state && info && x.event.stamp ≤ 20071231
  | .interest => materialRoleAccess i && !(info && x.impairAdministration)
  | .separatedJoint => info && separatedRelease x true
  | .trustPenalty => info && i.trustFundLiable
  | .affectedMisconduct => info
  | .committees | .resolvedCommittee => jointSession
  | .jointChief | .committeeDelegate => !x.onward || jointSession
  | .concerns => a.protectedWhistleblower
  | .president => federal && a.personalSignature && a.employeePaidEnough
  | .appointment => federal && a.employeePaidEnough && info
  | .treasury => federal && !x.oversightBoard
  | .justice => federal && (x.written || a.referred) && a.nexus != .none && a.nexus != .productionOrder
  | .taxProceeding => if a.nexus == .productionOrder then a.courtOrder else
      !a.adverseInvestigation && (a.nexus == .party || (a.nexus != .none && a.directNexus))
  | .payor => federal && info
  | .board => x.oversightBoard && !x.publiclyIdentifiable
  | .criminalOrder | .fugitive | .securityOrder | .specialOrder => federal && a.courtOrder
  | .missingChild => x.onward && a.courtOrder && (state || s.authority == .municipal)
  | .agencyCrime | .intelligence | .securityLead => federal && otherPartyFile x
  | .crimeLead => federal && otherPartyFile x && !x.taxpayerSupplied
  | .securityAgency => (federal || (state && x.onward)) && otherPartyFile x
  | .imminentDanger => (state || federal) && info
  | .imminentFlight => federal && info
  | .preparingOrder => federal
  | .evidence => if a.nexus == .productionOrder then a.courtOrder
      else !a.adverseInvestigation && (a.courtOrder || otherPartyFile x)
  | .treasuryAudit | .safeguardsAudit | .programAudit => federal && agencyAuditAllowed a
  | .census | .commerce | .competition | .treasuryStatistics | .agriculture | .budgetOffice =>
      if x.onward then !x.publiclyIdentifiable || i.role == .subject else federal
  | .lien => info && a.lienFiled
  | .certifiedDebt => info && a.statutoryCertifiedDebt
  | .whistleblowerStatus => info && x.written && !x.impairAdministration
  | .socialContribution => federal && [2,21,24].contains x.chapter
  | .laborPlan => federal && x.chapter == 1
  | .rail => federal && x.chapter == 22
  | .statePermits => state && info
  | .meansBenefits => info && a.benefit != .none &&
      (a.benefit != .compensation || (a.wagesOrSelfEmployment && !a.unearned))
  | .medicareMatch | .medicareRedisclosure => info && (!a.employerMatching || a.employeeStatements ≥ 20)
  | .educationRepay | .educationReinstate | .educationAid =>
      info && a.studentApproved && accessibleAgencyField x
  | .educationAudit => info && x.onward && !a.criminalOversight
  | .educationShare => info && x.onward && a.writtenConsent
  | .educationFurther => info && x.onward
  | .medicareLien => info && a.lienFiled && !a.inGoodStandingOnPlan && !a.appealNoPayment
  | .federalClaim | .occupational | .educationDefault | .healthDefault | .donorLocator | .socialStatement =>
      x.source == .address
  | .lostRefund => x.source == .identity || x.source == .address
  | .wagering => x.chapter == 35 && x.wagering4424
  | .road => federal && x.chapter == 36
  | .federalExcise | .exciseCollection => federal && [51,52,53].contains x.chapter
  | .officialStateCopy => s.specificallyStateAuthorized && s.stateCompelsCopy && x.onward &&
      (state || s.authority == .municipal)
  | .correction | .compromise | .preparer | .inquiry | .fuel | .governmentLevy
  | .whistleblowerAudit | .whistleblowerPayment | .whistleblowerHelp | .fraudCenter
  | .receivableCheck | .loan | .childSupport | .supportWages | .reduction | .personnelBenefit
  | .cashTransactions | .dcPension | .healthProgram | .drugCoverage | .partPremium | .exchange => info
  | .convention | .payment | .prison | .qualifiedContract | .erisa | .disciplinary | .personnel
  | .death | .customs | .archives | .processing => true

def privacyConditions (x : ReturnAccess) : Bool :=
  let s := x.controls
  x.event.valid && x.regulationRecipientAndForm && x.scopeAndUseConfirmed &&
    (!releaseWrittenRequired x.purpose || x.written) &&
    (x.chapter != 35 || x.wagering4424) &&
    (x.purpose == .officialStateCopy ||
      (disclosureAgentApproved s && (!s.stateCompelsCopy || x.event.year < 1979 || s.confidentialityLaw))) &&
    (!releaseSafetyApplies x.purpose || releaseSafeguards s) && finalDisposal x &&
    !(taxSectionInterest x.purpose && x.interest.otherPassThroughIdentityList) &&
    !(disclosureBarI x.purpose && x.agency.adverseInvestigation)
def releasePrescreen (x : ReturnAccess) :=
  x.source != .anonymous && privacyConditions x && routeLimits x
def disclosureNotices (x : ReturnAccess) : List Date :=
  let d := x.event
  let m := 3*((d.month+2)/3)
  let endQuarter : Date := ⟨d.year,m,if m == 3 || m == 12 then 31 else 30⟩
  let report := [plusDays 30 endQuarter]
  if !d.valid then [] else
  match x.purpose with
  | .appointment => [plusDays 3 d] ++ (if x.agency.executiveException then [] else report)
  | .president => if x.agency.executiveException then [] else report
  | .whistleblowerAudit | .whistleblowerPayment => [plusDays 60 d]
  | .medicareMatch => [plusDays 120 d]
  | .programAudit => (x.agency.auditCompleted.map (plusDays 90)).toList
  | _ => []
structure ReturnAccessEffect where
  protectedMaterial : Bool
  clearsStatedChecks : Bool
  caJointResponse : Bool
  keepAccounting : Bool
  requiresSafeguards : Bool
  contractorReviewHalfMonths : Option Nat
  nominalNotices : List Date
  incidentIfEstablished : Option Proceedings.Disclosure
  deriving Repr,DecidableEq,ToJson
def returnAccessEffect (x : ReturnAccess) : ReturnAccessEffect :=
  ⟨x.source != .anonymous, releasePrescreen x, x.purpose == .separatedJoint && separatedRelease x false,
   disclosureLogged x, releaseSafetyApplies x.purpose,
   if x.controls.agent then some (reviewHalfMonths x.controls) else none,
   disclosureNotices x, x.exposure.map Proceedings.disclosure⟩
def runAccess (x : ReturnAccess) : Option ReturnAccessEffect :=
  if x.event.valid then some (returnAccessEffect x) else none
def jointPrivacyRequest : ReturnAccess :=
  {purpose := .separatedJoint,source := .thirdParty, chapter := 1, event := ⟨2025,4,15⟩,
   written := true,regulationRecipientAndForm := true, scopeAndUseConfirmed := true,
   controls := {authority := .nongovernment}, interest := {separated := true,assessedCollectible := true}}
theorem separated_joint_states :
    releasePrescreen jointPrivacyRequest ∧ !separatedRelease jointPrivacyRequest false ∧
    !releasePrescreen {jointPrivacyRequest with written := false} := by decide +kernel
theorem municipal_access_threshold :
    let subject : AccessControls :=
      {authority := .municipal,population := 250000,allImposeWageOrIncome := true,treasuryAgreement := true}
    !regionalTaxAudience subject ∧ regionalTaxAudience {subject with population := 250001} := by decide +kernel
theorem shareholder_access_threshold :
    materialRoleAccess {role := .recordStock,stockBps := 100} ∧
    !materialRoleAccess {role := .recordStock,stockBps := 99} := by decide +kernel
theorem agent_review_period :
    reviewHalfMonths {contractMonths := 35} = 35 ∧ reviewHalfMonths {contractMonths := 36} = 72 := by decide +kernel
theorem anonymous_material_not_a_return (x : ReturnAccess) :
    releasePrescreen {x with source := .anonymous} = false := by simp [releasePrescreen]

def materialInterestRows (x : ReturnAccess) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let s := x.controls
  let i := x.interest
  let n := s.authority
  let t := x.source
  let p := x.purpose
  let classified := t != .anonymous
  let q := releasePrescreen x
  let use (r : ReleasePurpose) := traceIf (q && p == r) "Checks satisfied under stated purpose"
  let part (r : ReleasePurpose) (b : Bool) := ok (q && p == r && b)
  let member (r : MaterialRole) := part .interest (r == i.role)
  let security := [ReleasePurpose.securityLead,.intelligence,.securityOrder,.securityAgency,.specialOrder,.preparingOrder].contains p

  List.flatten
    [[[traceIf classified "Confidential unless independently authorized"],
      [ok (classified && (n == .federal || n == .officialFormer))],
      [ok (classified && n != .nongovernment && n != .federal)],
      [ok (classified && (n == .nongovernment || s.agent))],
      [traceIf classified "Confidential unless independently authorized"],
      [ok classified],
      [ok (t == .returnForm)],
      [ok (classified && t != .returnForm)],
      [ok (classified && [FileClass.identity,.address,.reported,.thirdParty].contains t)],
      [ok (t == .rulingFile)],
      [ok (t == .pricingAgreement)],
      [ok (t == .closingAgreement)],
      [ok (!classified)],
      [ok (t == .reported || x.taxpayerSupplied)]],
     List.replicate 3 [ok (p == .treasury || p == .stateTax || p == .justice || p == .taxProceeding)],
     [[ok (statisticsPurpose p || p == .treasury || p == .justice || p == .taxProceeding)],
      [ok (statisticsPurpose p || p == .treasury || p == .justice || p == .taxProceeding)],
      [ok (regionalTaxAudience s)],
      [ok (n == .state)],
      [ok (n == .municipal && regionalTaxAudience s)],
      [countIf (s.population > 250000) s.population],
      [ok s.allImposeWageOrIncome],
      [ok s.treasuryAgreement],
      [ok (n == .stateGroup && regionalTaxAudience s)],
      [ok (n == .stateGroup && regionalTaxAudience s)],
      [ok s.treasuryAgreement],
      [ok (n == .stateGroup && regionalTaxAudience s)],
      [countIf (n == .stateGroup) s.municipalityCount],
      [ok s.allImposeWageOrIncome],
      [ok s.stateAuthorityToAdminister],
      [countIf (s.population > 250000) s.population],
      [ok (n == .stateGroup && regionalTaxAudience s)],
      [traceIf (n == .stateGroup && !disclosureAgentApproved s) "Agent barred"],
      [ok (s.agent && s.contractRequirements)],
      [traceIf (s.agent && s.reviewAgreement) "Onsite", countIf s.agent (reviewHalfMonths s)],
      [ok (s.agent && s.findingsFiled)],
      [ok (s.agent && s.currentYearCertified)],
      [ok (s.agent && s.currentYearCertified)],
      [ok (t == .identity || t == .address)],
      [ok (classified && x.inspecting)],
      [ok (classified && !x.inspecting)],
      [ok (n == .federal)],
      [ok s.topExecutive],
      [ok security],
      [use .consent],
      [use .stateTax],
      [use .stateAudit],
      [use .stateAudit],
      [use .stateRecovery],
      [traceIf (p == .stateTax && n == .state && !s.healthRecordsContract && !s.exceptedIn1993) "Suspended"]],
     List.replicate 4 [ok (p == .stateTax && s.healthRecordsContract)],
     [[ok (p == .stateTax && s.exceptedIn1993)],
      [use .stateSignature],
      [dateIf (p == .stateSignature) ⟨2007,12,31⟩],
      [ok (p == .stateTax && n == .stateGroup)],
      [use .interest],
      [ok (p == .interest && [MaterialRole.subject,.giftSpouse,.child1g].contains i.role)],
      [member .subject],
      [member .giftSpouse],
      [member .child1g],
      [member .jointFiler],
      [member .partner],
      [ok (p == .interest && [MaterialRole.directorDesignee,.authorizedOfficer,.recordStock,.yearS,.dissolved].contains i.role)],
      [member .directorDesignee],
      [member .authorizedOfficer],
      [member .recordStock],
      [member .yearS],
      [member .dissolved],
      [ok (p == .interest && (i.role == .estateFiduciary || i.role == .estateHeir))],
      [member .estateFiduciary],
      [member .estateHeir],
      [ok (p == .interest && (i.role == .trustee || i.role == .beneficiary))],
      [member .trustee],
      [member .beneficiary],
      [ok (q && p == .interest && i.guardian)],
      [ok (p == .interest && (i.role == .decedentFiduciary || i.role == .decedentHeir))],
      [member .decedentFiduciary],
      [member .decedentHeir],
      [ok (q && p == .interest && (i.role == .bankruptcy || i.role == .receiver))],
      [member .bankruptcy],
      [member .receiver],
      [ok (q && p == .interest && (i.role == .bankruptcy || i.role == .receiver))],
      [member .trustee1398],
      [member .debtor1398],
      [traceIf (i.role == .trustee1398 && i.involuntary && !i.enteredOrAuthorized) "Withhold pending court action"],
      [ok (q && taxSectionInterest p && p != .affectedMisconduct && i.authorizedAttorney)],
      [ok (q && p == .interest && t != .returnForm && !x.impairAdministration)],
      [use .separatedJoint]],
     List.replicate 3 [use .trustPenalty],
     [[traceIf (taxSectionInterest p && i.otherPassThroughIdentityList) "Exclude schedule"]],
     List.replicate 4 [use .affectedMisconduct]]

def administrationAccessRows (x : ReturnAccess) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (d : Option Date) := dateIf d.isSome (d.getD x.event)
  let a := x.agency
  let t := x.source
  let p := x.purpose
  let q := releasePrescreen x
  let use (r : ReleasePurpose) := traceIf (q && p == r) "Checks satisfied under stated purpose"
  let part (r : ReleasePurpose) (b : Bool) := ok (q && p == r && b)
  let identity := t == .identity || t == .address
  let audit := [ReleasePurpose.treasuryAudit,.safeguardsAudit,.programAudit].contains p

  List.flatten
    [[[use .committees],
      [use .jointChief],
      [use .resolvedCommittee],
      [use .committeeDelegate],
      [use .committeeDelegate],
      [use .concerns]],
     List.replicate 5 [use .president],
     [[use .appointment],
      [countIf (q && p == .appointment) 3],
      [countIf (q && p == .appointment) 10],
      [use .appointment],
      [use .appointment],
      [dateIf (p == .appointment) (plusDays 3 x.event)],
      [ok ((p == .president || p == .appointment) && a.employeePaidEnough)],
      [ok ((p == .president || p == .appointment) && a.employeePaidEnough)],
      [day (if (p == .president || p == .appointment) && !a.executiveException then (disclosureNotices x).getLast? else none)],
      [use .treasury],
      [use .justice],
      [part .justice (a.nexus == .party)],
      [part .justice (a.nexus == .item)],
      [part .justice (a.nexus == .transaction)],
      [use .justice],
      [part .justice a.referred],
      [part .justice x.written],
      [use .taxProceeding],
      [part .taxProceeding (a.nexus == .party)],
      [part .taxProceeding (a.nexus == .item)],
      [part .taxProceeding (a.nexus == .transaction)],
      [part .taxProceeding (a.nexus == .productionOrder)],
      [ok (p == .taxProceeding && a.nexus != .productionOrder && a.adverseInvestigation)],
      [use .payor],
      [traceIf (x.oversightBoard && p == .treasury) "Board restricted"]],
     List.replicate 4 [use .board],
     [[use .criminalOrder],
      [part .criminalOrder (!a.grandJury && !a.investigation)],
      [part .criminalOrder a.investigation],
      [part .criminalOrder a.grandJury]],
     List.replicate 5 [use .criminalOrder],
     List.replicate 6 [use .missingChild],
     [[use .agencyCrime],
      [part .agencyCrime (!a.grandJury && !a.investigation)],
      [part .agencyCrime a.investigation],
      [part .agencyCrime a.grandJury]],
     List.replicate 6 [use .agencyCrime],
     [[part .agencyCrime identity],
      [use .crimeLead],
      [use .crimeLead],
      [use .imminentDanger],
      [use .imminentFlight],
      [use .securityLead],
      [use .preparingOrder],
      [part .securityLead identity],
      [part .evidence (!otherPartyFile x && a.courtOrder)],
      [part .evidence (!otherPartyFile x && a.courtOrder)],
      [part .evidence (a.nexus == .productionOrder)],
      [part .evidence (otherPartyFile x)],
      [ok (p == .evidence && a.adverseInvestigation && a.nexus != .productionOrder)],
      [use .evidence],
      [use .evidence]],
     List.replicate 5 [use .fugitive],
     [[traceIf (disclosureBarI p && a.adverseInvestigation) "Block disclosure"],
      [use .securityAgency],
      [part .securityAgency x.onward]],
     List.replicate 4 [use .securityAgency],
     [[part .securityAgency identity]],
     List.replicate 7 [use .intelligence],
     [[part .intelligence identity]],
     List.replicate 4 [use .securityOrder],
     List.replicate 4 [use .specialOrder],
     [[part .specialOrder x.onward],
      [ok (q && (p == .treasuryAudit || p == .safeguardsAudit))],
      [use .treasuryAudit],
      [use .safeguardsAudit],
      [ok (q && (p == .treasuryAudit || p == .safeguardsAudit))]],
     List.replicate 4 [use .programAudit],
     List.replicate 4 [day (if p == .programAudit then a.auditCompleted.map (plusDays 90) else none)],
     [[use .programAudit],
      [traceIf (audit && !agencyAuditAllowed a) "Audit unavailable"],
      [ok (audit && a.notifiedJointCommittee)],
      [countIf (audit && 3*a.opposingWithinThirty ≥ 2*a.totalMembers) a.opposingWithinThirty]]]

def assistanceAccessRows (x : ReturnAccess) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let s := x.controls
  let a := x.agency
  let i := x.interest
  let p := x.purpose
  let q := releasePrescreen x
  let use (r : ReleasePurpose) := traceIf (q && p == r) "Checks satisfied under stated purpose"
  let part (r : ReleasePurpose) (b : Bool) := ok (q && p == r && b)

  List.flatten
    [[[ok (q && (p == .census || p == .commerce))],
      [use .census],
      [use .commerce],
      [ok (q && (p == .census || p == .commerce))],
      [use .competition],
      [use .treasuryStatistics],
      [traceIf (statisticsPurpose p && x.onward && x.publiclyIdentifiable && i.role != .subject) "Restrict onward use"],
      [use .agriculture],
      [use .budgetOffice],
      [use .compromise],
      [use .lien],
      [use .correction],
      [use .convention],
      [use .preparer],
      [use .inquiry]],
     List.replicate 3 [use .fuel],
     List.replicate 8 [use .governmentLevy],
     [[use .payment],
      [use .prison],
      [part .prison s.agent]],
     List.replicate 3 [use .prison],
     [[part .prison x.onward]],
     List.replicate 4 [use .certifiedDebt],
     [[use .qualifiedContract],
      [use .whistleblowerHelp],
      [ok (q && [ReleasePurpose.whistleblowerAudit,.whistleblowerPayment,.whistleblowerStatus].contains p)],
      [dateIf (p == .whistleblowerAudit) (plusDays 60 x.event)],
      [dateIf (p == .whistleblowerPayment) (plusDays 60 x.event)]],
     List.replicate 3 [use .whistleblowerStatus],
     [[traceIf (p == .whistleblowerStatus && x.impairAdministration) "Status withheld"]],
     List.replicate 3 [use .fraudCenter],
     [[part .fraudCenter (!a.isPreparer)],
      [part .fraudCenter a.isPreparer]],
     List.replicate 3 [use .fraudCenter],
     [[part .fraudCenter a.filedElectronically],
      [part .fraudCenter a.isPrepared],
      [part .fraudCenter a.fraudConfirmed],
      [part .fraudCenter a.reportingThreat],
      [use .fraudCenter]],
     List.replicate 3 [part .fraudCenter (!a.isPreparer)],
     [[part .fraudCenter a.isPreparer],
      [use .fraudCenter],
      [use .receivableCheck]]]

def agencyAccessRows (x : ReturnAccess) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let s := x.controls
  let a := x.agency
  let n := s.authority
  let p := x.purpose
  let q := releasePrescreen x
  let use (r : ReleasePurpose) := traceIf (q && p == r) "Checks satisfied under stated purpose"
  let part (r : ReleasePurpose) (b : Bool) := ok (q && p == r && b)
  let benefit (r : ProtectedBenefit) := part .meansBenefits (r == a.benefit)
  let medicare := p == .medicareMatch || p == .medicareRedisclosure

  List.flatten
    [[[ok (q && [ReleasePurpose.socialContribution,.laborPlan,.rail].contains p)],
      [use .socialContribution],
      [use .laborPlan],
      [use .rail],
      [use .erisa]],
     List.replicate 3 [use .loan],
     [[ok (q && (p == .disciplinary || p == .personnel))]],
     List.replicate 4 [use .disciplinary],
     [[use .personnel]],
     List.replicate 3 [use .death],
     List.replicate 6 [use .childSupport],
     [[part .childSupport (n == .municipal || n == .state)],
      [part .childSupport (n == .tribe)],
      [part .meansBenefits (!a.unearned)],
      [part .meansBenefits a.unearned],
      [use .meansBenefits],
      [use .meansBenefits],
      [benefit .stateA],
      [benefit .medicaid],
      [benefit .supplement],
      [benefit .statePlan],
      [benefit .unemployed],
      [benefit .nutrition],
      [benefit .supplemental],
      [benefit .veteranPension],
      [benefit .indemnity],
      [benefit .care],
      [benefit .compensation],
      [benefit .housing],
      [ok (p == .meansBenefits && a.benefit == .compensation && a.wagesOrSelfEmployment)]],
     List.replicate 3 [use .supportWages],
     List.replicate 4 [use .statePermits],
     List.replicate 7 [use .reduction],
     [[part .reduction x.onward],
      [part .reduction x.onward],
      [use .personnelBenefit],
      [use .personnelBenefit]],
     List.replicate 7 [use .medicareMatch],
     List.replicate 5 [use .medicareRedisclosure],
     [[part .medicareRedisclosure s.agent],
      [ok (q && medicare)],
      [dateIf (p == .medicareMatch) (plusDays 120 x.event)]],
     List.replicate 3 [ok (q && medicare)],
     [[countIf (medicare && a.employeeStatements ≥ 20) a.employeeStatements]]]

def exchangeAccessRows (x : ReturnAccess) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let s := x.controls
  let a := x.agency
  let n := s.authority
  let p := x.purpose
  let q := releasePrescreen x
  let use (r : ReleasePurpose) := traceIf (q && p == r) "Checks satisfied under stated purpose"
  let part (r : ReleasePurpose) (b : Bool) := ok (q && p == r && b)
  let school := [ReleasePurpose.educationRepay,.educationAid,.educationReinstate,.educationAudit,.educationShare,.educationFurther].contains p
  let field (r : EducationField) := ok (q && accessibleAgencyField x && r == a.field)

  List.flatten
    [[[use .educationRepay],
      [field .identity],
      [field .status],
      [field .adjustedGross],
      [field .exemptions],
      [field .dependents],
      [field .missing],
      [use .educationReinstate],
      [part .educationReinstate (a.field != .earnings)],
      [part .educationReinstate (a.field == .earnings)],
      [use .educationAid],
      [part .educationAid (accessibleAgencyField {x with purpose := .educationRepay})],
      [field .earnings],
      [field .totalTax],
      [field .credit25A],
      [field .iraDistribution],
      [field .iraContribution],
      [field .exemptInterest],
      [field .pension],
      [part .educationAid ([EducationField.scheduleA,.scheduleB,.scheduleD,.scheduleE,.scheduleF,.scheduleH].contains a.field)],
      [field .scheduleA],
      [field .scheduleB],
      [field .scheduleD],
      [field .scheduleE],
      [field .scheduleF],
      [field .scheduleH],
      [field .netC]],
     List.replicate 4 [use .educationAudit],
     [[traceIf (p == .educationAudit && a.criminalOversight) "Oversight excludes criminal investigations"]],
     List.replicate 5 [use .educationShare],
     List.replicate 6 [use .educationFurther],
     List.replicate 4 [ok (q && school)],
     List.replicate 3 [use .customs],
     [[use .cashTransactions],
      [part .cashTransactions (n == .federal)],
      [part .cashTransactions (n == .state || n == .municipal)],
      [part .cashTransactions (n == .foreign)],
      [use .cashTransactions],
      [use .dcPension],
      [use .dcPension],
      [use .archives],
      [use .healthProgram]],
     List.replicate 5 [use .drugCoverage],
     List.replicate 10 [use .partPremium],
     List.replicate 5 [part .partPremium x.onward],
     List.replicate 7 [use .exchange],
     [[part .exchange x.onward]],
     List.replicate 3 [use .exchange],
     List.replicate 5 [use .medicareLien],
     [[ok (p == .medicareLien && a.lienFiled && !a.inGoodStandingOnPlan && !a.appealNoPayment)],
      [use .lostRefund],
      [use .federalClaim],
      [part .federalClaim s.agent],
      [use .occupational]],
     List.replicate 6 [use .educationDefault],
     List.replicate 4 [part .educationDefault x.onward],
     [[use .healthDefault]],
     List.replicate 4 [part .healthDefault x.onward],
     [[use .donorLocator],
      [use .donorLocator],
      [traceIf (p == .donorLocator && s.useCompleted) "Destroy after use"],
      [use .socialStatement]]]

def protectionAccessRows (x : ReturnAccess) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let s := x.controls
  let n := s.authority
  let t := x.source
  let p := x.purpose
  let classified := t != .anonymous
  let q := releasePrescreen x
  let use (r : ReleasePurpose) := traceIf (q && p == r) "Checks satisfied under stated purpose"
  let z := releaseSafetyApplies p
  let endUse := z && s.useCompleted

  List.flatten
    [[[use .processing],
      [use .federalExcise],
      [use .exciseCollection],
      [traceIf (x.chapter == 35 && !x.wagering4424) "Only as prescribed by 4424"],
      [use .road],
      [ok x.regulationRecipientAndForm],
      [ok (q && x.copyRequested)],
      [ok (q && x.onward)],
      [ok (q && x.copyRequested)],
      [traceIf (disclosureLogged x) "Permanent accounting"]],
     List.replicate 7 [dateIf (disclosureLogged x) (plusDays 90 ⟨x.event.year,12,31⟩)],
     [[ok z],
      [ok (z && s.records)],
      [ok (z && s.secured)],
      [ok (z && s.restrictedAccess)],
      [ok (z && s.prescribedSafeguards)],
      [ok (z && s.reports)],
      [ok endUse],
      [ok (endUse && n != .federal && p != .exchange && finalDisposal x)],
      [ok (endUse && (n == .federal || p == .exchange) && finalDisposal x)],
      [ok (endUse && s.disposal == .returnFiles)],
      [ok (endUse && (s.disposal == .madeUnusable || s.disposal == .completeDestruction))],
      [ok (endUse && s.disposal == .retained && finalDisposal x)],
      [ok (p == .donorLocator && s.useCompleted && s.disposal == .completeDestruction)],
      [ok (z && s.inProceedingPublicRecord)],
      [ok z]],
     List.replicate 5 [use .safeguardsAudit],
     [[checkIf (z && !releaseSafeguards s) "Administrative review"],
      [traceIf (s.stateCompelsCopy && !s.confidentialityLaw && x.event.year ≥ 1979 && p != .officialStateCopy) "State copy protection required"],
      [use .officialStateCopy],
      [traceIf (s.agent && !disclosureAgentApproved s && p != .officialStateCopy) "Agent barred"],
      [ok (s.agent && s.contractRequirements)],
      [countIf (s.agent && s.reviewAgreement) (reviewHalfMonths s)],
      [ok (s.agent && s.findingsFiled)],
      [ok (s.agent && s.currentYearCertified)],
      [ok (s.agent && s.currentYearCertified)],
      [checkIf classified "Regulatory restrictions"]]]

def confidentialityReviewRows (x : ReturnAccess) : TradeRows :=
  materialInterestRows x ++
    administrationAccessRows x ++
    assistanceAccessRows x ++
    agencyAccessRows x ++
    exchangeAccessRows x ++
    protectionAccessRows x

def disclosurePolicyCalcRule (k : String) (x : ReturnAccess) : Option (Resolution ReturnAccessEffect) := do
  guard (["US:6103"].contains k)
  let r ← runAccess x
  return .onlyWhen true r r

theorem disclosurePolicyCalc_exact (k : String) (x : ReturnAccess) (r : ReturnAccessEffect) :
    resolve (disclosurePolicyCalcRule k) x = some r ↔ permits (disclosurePolicyCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ReturnDisclosureInquiry where
  | confidentialityReview (facts : ReturnAccess)
  deriving Repr, ToJson, FromJson

def disclosurePolicyPlan : ReturnDisclosureInquiry → Plan TradeEffect
  | .confidentialityReview x => ⟨"US:6103",confidentialityReviewRows x⟩

abbrev disclosurePolicyRule := readPlan disclosurePolicyPlan
theorem disclosurePolicy_cases (k : String) (x : ReturnDisclosureInquiry) (v : Judgments TradeEffect) :
    resolve (disclosurePolicyRule k) x = some v ↔ permits (disclosurePolicyRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
