import TaxLaw.CheckCaliforniaConsentPeriod
import TaxLaw.CheckCaliforniaDeficiencyService
import TaxLaw.CheckCaliforniaEnforcedOverpayment
import TaxLaw.DisclosureApplicants
import TaxLaw.RefundClockCalendar

namespace TaxLaw.CheckCalifornia.CitationDisputes
open Lean California StatutoryCheck

/- RTC §422.7. The board's annual duties do not depend on a parcel's eligibility. -/

inductive LocalApproval where
  | city (countyBoardApproved : Bool)
  | countyOrConsolidatedCity (withinCitySphere consentingCity : Bool)
  deriving Repr, ToJson, FromJson

structure UrbanParcel where
  signed : Date
  accepted : Date
  recorded : Option Date
  firstDay : Date
  firstDayOutOfContract : Date
  initialTermInMonths : Nat
  ordinanceAfterPublicHearingBeforeContract : Bool
  localApproval : LocalApproval
  withinZoneAndDesignatedFarmingPreserve : Bool
  censusUrbanizedAreaPopulation : Nat
  williamsonAtZoneEstablishmentOrPriorThreeYears : Bool
  voluntaryOnVacantUnimprovedOrBlightedLand : Bool
  singleOrContiguousParcels : Bool
  acresNumerator : Nat
  acresDenominator : Nat
  wholeDedicatedToAgricultureExcludingTimber : Bool
  dwellingsProhibited : Bool
  cancellationFeeNotice : Bool
  supportStructuresPermitted : Bool
  organicProgramSubstancesPermitted : Bool
  unrestricted110Cents : Nat
  unrestricted110_1Cents : Nat
  deriving Repr, ToJson, FromJson

inductive UrbanQuestion where
  | publicationForLien2025 | publicationIn2025ForLien2026
  | noContract | lien2025 (parcel : UrbanParcel)
  deriving Repr, ToJson, FromJson

inductive UrbanEffect where
  | boardDuties (dollarsPerAcre : Nat) (thirtiethDayAfterPublication informAssessorsBy : Date)
  | restrictedOpenSpaceUnder51042f (conditionalCentsNumerator acresDenominator : Nat)
  deriving Repr, ToJson, DecidableEq

def authority : LocalApproval → Bool
  | .city county => county
  | .countyOrConsolidatedCity sphere city => !sphere || city

def urbanTerms (p : UrbanParcel) : Bool :=
  authority p.localApproval && p.ordinanceAfterPublicHearingBeforeContract &&
  p.withinZoneAndDesignatedFarmingPreserve && p.censusUrbanizedAreaPopulation ≥ 250000 &&
  !p.williamsonAtZoneEstablishmentOrPriorThreeYears && p.voluntaryOnVacantUnimprovedOrBlightedLand &&
  p.initialTermInMonths ≥ 60 && p.singleOrContiguousParcels && p.acresDenominator > 0 &&
  p.acresNumerator * 10 ≥ p.acresDenominator && p.acresNumerator ≤ 3 * p.acresDenominator &&
  p.wholeDedicatedToAgricultureExcludingTimber && p.dwellingsProhibited && p.cancellationFeeNotice &&
  p.supportStructuresPermitted && p.organicProgramSubstancesPermitted

def zoneAndTerm (p : UrbanParcel) : Prop :=
  (match p.localApproval with
    | .city county => county = true
    | .countyOrConsolidatedCity sphere city => sphere = true → city = true) ∧
  p.withinZoneAndDesignatedFarmingPreserve ∧ p.ordinanceAfterPublicHearingBeforeContract ∧
  p.voluntaryOnVacantUnimprovedOrBlightedLand ∧ ¬p.williamsonAtZoneEstablishmentOrPriorThreeYears ∧
  250000 ≤ p.censusUrbanizedAreaPopulation ∧ 5 * 12 ≤ p.initialTermInMonths ∧
  p.singleOrContiguousParcels ∧ 0 < p.acresDenominator ∧
  p.acresDenominator ≤ p.acresNumerator * 10 ∧ 3 * p.acresDenominator ≥ p.acresNumerator ∧
  p.dwellingsProhibited ∧ p.wholeDedicatedToAgricultureExcludingTimber ∧ p.cancellationFeeNotice ∧
  p.organicProgramSubstancesPermitted ∧ p.supportStructuresPermitted

theorem urbanTerms_agree (p : UrbanParcel) : urbanTerms p = true ↔ zoneAndTerm p := by
  cases h : p.localApproval <;> simp [urbanTerms, zoneAndTerm, h, authority] <;> grind

def urbanDates (p : UrbanParcel) : Bool :=
  p.signed.valid && p.accepted.valid && p.firstDay.valid && p.firstDayOutOfContract.valid &&
  2014 ≤ p.signed.year && p.signed.stamp ≤ p.firstDay.stamp && p.accepted.stamp ≤ p.firstDay.stamp &&
  p.firstDay.stamp < p.firstDayOutOfContract.stamp

def recordedAtLien (p : UrbanParcel) : Bool :=
  p.recorded.any fun d => d.valid && p.signed.stamp ≤ d.stamp && p.accepted.stamp ≤ d.stamp &&
    d.stamp ≤ 20250101

def missingUrban := "核实城市农业区、合同条款、存续日期、面积及留置权日登记。"

def irrigatedNumerator (p : UrbanParcel) :=
  min (2020000 * p.acresNumerator)
    (min (p.unrestricted110Cents * p.acresDenominator) (p.unrestricted110_1Cents * p.acresDenominator))

def leastAssessment (p : UrbanParcel) (n : Nat) : Prop :=
  let a := 20200 * 100 * p.acresNumerator
  let b := p.unrestricted110Cents * p.acresDenominator
  let c := p.unrestricted110_1Cents * p.acresDenominator
  n ≤ a ∧ n ≤ b ∧ n ≤ c ∧ (n = a ∨ n = b ∨ n = c)

theorem minimum_agrees (p : UrbanParcel) (n : Nat) :
    irrigatedNumerator p = n ↔ leastAssessment p n := by
  simp only [irrigatedNumerator,leastAssessment,Nat.reduceMul]
  omega

def urbanRun : UrbanQuestion → Outcome UrbanEffect
  | .publicationForLien2025 => .ordinary (.boardDuties 20200 (Statute.plusDays 30 ⟨2024,8,2⟩) ⟨2025,1,1⟩)
  | .publicationIn2025ForLien2026 => .ordinary (.boardDuties 20900 (Statute.plusDays 30 ⟨2025,8,1⟩) ⟨2026,1,1⟩)
  | .noContract => .outside
  | .lien2025 p =>
    if !urbanDates p then .needs missingUrban
    else if p.firstDay.stamp > 20250101 || p.firstDayOutOfContract.stamp ≤ 20250101 then .outside
    else if urbanTerms p && recordedAtLien p then
      .special (.restrictedOpenSpaceUnder51042f (irrigatedNumerator p) p.acresDenominator)
    else .needs missingUrban

def urbanLaw (q : UrbanQuestion) (y : Outcome UrbanEffect) : Prop :=
  match q with
  | .publicationForLien2025 => y = .ordinary (.boardDuties 20200 ⟨2024,9,1⟩ ⟨2025,1,1⟩)
  | .publicationIn2025ForLien2026 => y = .ordinary (.boardDuties 20900 ⟨2025,8,31⟩ ⟨2026,1,1⟩)
  | .noContract => y = .outside
  | .lien2025 p =>
    let covered := p.firstDay.stamp ≤ 20250101 ∧ 20250101 < p.firstDayOutOfContract.stamp
    let facts := recordedAtLien p = true ∧ zoneAndTerm p
    (urbanDates p ∧ ¬covered ∧ y = .outside) ∨
    ((¬urbanDates p ∨ (covered ∧ ¬facts)) ∧ y = .needs missingUrban) ∨
    (urbanDates p ∧ covered ∧ facts ∧
      ∃ n, leastAssessment p n ∧ y = .special (.restrictedOpenSpaceUnder51042f n p.acresDenominator))

theorem urban_agrees (q : UrbanQuestion) (y : Outcome UrbanEffect) : urbanRun q = y ↔ urbanLaw q y := by
  cases q with
  | noContract => exact eq_comm
  | publicationForLien2025 =>
    have h : Statute.plusDays 30 ⟨2024,8,2⟩ = ⟨2024,9,1⟩ := by decide +kernel
    simp [urbanRun,urbanLaw,h,eq_comm]
  | publicationIn2025ForLien2026 =>
    have h : Statute.plusDays 30 ⟨2025,8,1⟩ = ⟨2025,8,31⟩ := by decide +kernel
    simp [urbanRun,urbanLaw,h,eq_comm]
  | lien2025 p =>
    simp [urbanRun,urbanLaw,←urbanTerms_agree,←minimum_agrees]
    grind

def garden : UrbanParcel :=
  ⟨⟨2024,8,31⟩,⟨2024,9,26⟩,some ⟨2024,10,20⟩,⟨2024,10,21⟩,⟨2029,10,21⟩,60,
   true,.city true,true,250000,false,true,true,7,4,true,true,true,true,true,4500000,3200000⟩

def urban : Rule := rule urbanLaw urbanRun urban_agrees (.lien2025 garden)

theorem garden_boundaries :
    urbanRun (.lien2025 garden) = .special (.restrictedOpenSpaceUnder51042f 12800000 4) ∧
    urbanRun (.lien2025 {garden with acresNumerator := 1, acresDenominator := 10}) =
      .special (.restrictedOpenSpaceUnder51042f 2020000 10) ∧
    urbanRun (.lien2025 {garden with acresNumerator := 12, unrestricted110Cents := 900000}) =
      .special (.restrictedOpenSpaceUnder51042f 3600000 4) ∧
    urbanRun (.lien2025 {garden with acresNumerator := 13}) = .needs missingUrban ∧
    urbanRun (.lien2025 {garden with firstDayOutOfContract := ⟨2025,1,1⟩}) = .outside := by decide +kernel

/- RTC §19192. Test both the named Part 11 and the effect of disregarding
   filings supported solely by that part. An ordinary §18601 return also
   has a Part 10.2 basis and cannot be disregarded by this comparison. -/
open StateProcedureLaw (ApplicantProfile EntityActivity eligibleApplicant recentWaivableSource)

def qualifiedEntity (a : EntityActivity) : Prop :=
  a.kind ≠ .other ∧ (a.kind = .trust → a.everTrustAdministrationInState → a.localAdministrationInconsequential) ∧
  ¬a.entityOrPredecessorEverFiled ∧ ¬a.entityOrPredecessorFTBInquiry ∧
  a.voluntaryBeforeUnilateralContact ∧ a.prescribedApplicationFiled ∧ a.fullAccurateSixYearActivities ∧
  ¬a.organizedUnderCaliforniaLaw ∧ ¬a.qualifiedOrRegisteredSecretary ∧
  (a.staffedPermanentCaliforniaFacility → a.onlyContractStoragePublicWarehouse)

theorem entity_agrees (a : EntityActivity) :
    Disputes.admitted (StateProcedureLaw.activityHistory a) = true ↔ qualifiedEntity a := by
  cases h : a.kind <;>
    simp [Disputes.admitted, StateProcedureLaw.activityHistory, StateProcedureLaw.disclosureType,
      qualifiedEntity,h] <;> grind

def definedRole (p : ApplicantProfile) : Prop :=
  let individual := p.nonresidentOnSigning = true ∧ p.holder = .individual
  let applied := p.allHolderMaterialFactsDisclosedOnEntityApplication = true ∧ p.activity.prescribedApplicationFiled
  match p.role with
  | .entity => qualifiedEntity p.activity
  | .sShareholder => applied ∧ p.activity.kind = .sCorporation23800 ∧ individual
  | .llcMember => applied ∧ p.activity.kind = .llc17941d ∧
    (individual ∨ ((p.holder = .corporation ∨ p.holder = .llc) ∧
      ¬p.corporateOrLLCHolderOrganizedInState ∧ ¬p.corporateOrLLCHolderQualifiedOrRegistered))
  | .contingentBeneficiary | .fixedBeneficiary =>
    applied ∧ individual ∧ p.nonresidentAllSixPrecedingYears ∧ p.activity.kind = .trust ∧
    (p.activity.everTrustAdministrationInState → p.activity.localAdministrationInconsequential)
  | .partner => applied ∧ individual ∧
    (p.activity.kind = .partnership17008 ∨ p.activity.kind = .limited17935d ∨ p.activity.kind = .limitedLiability17948)
  | .other => False

theorem role_agrees (p : ApplicantProfile) : eligibleApplicant p = true ↔ definedRole p := by
  cases h : p.role
  case entity => simpa [eligibleApplicant,definedRole,h] using entity_agrees p.activity
  case partner =>
    cases k : p.activity.kind <;> simp [eligibleApplicant,definedRole,h,k,
      StateProcedureLaw.disclosureType,StateProcedureLaw.individualOwner] <;> grind
  all_goals
    simp [eligibleApplicant,definedRole,h,StateProcedureLaw.qualifiedTrustApplication,
      StateProcedureLaw.individualOwner,StateProcedureLaw.entityOwner,StateProcedureLaw.activityHistory] <;> grind

def sourceUnder19192 (p : ApplicantProfile) : Prop :=
  definedRole p ∧
    match p.role with
    | .entity => True
    | .fixedBeneficiary | .contingentBeneficiary => p.itemIncomeFromApplyingEntity = true
    | .sShareholder | .partner | .llcMember =>
      p.holder = .individual →
        p.itemIncomeFromCalifornia ∧ p.itemIncomeFromApplyingEntity ∧ ¬p.queriedYearResidentAndRequiredToFile
    | .other => False

theorem source_agrees (p : ApplicantProfile) : recentWaivableSource p = true ↔ sourceUnder19192 p := by
  cases h : p.role <;> simp [recentWaivableSource,sourceUnder19192,h,role_agrees] <;> grind

structure Disclosure where
  application : ApplicantProfile
  everyPriorFTBReturnReliesSolelyOnPart11 : Bool
  sixPrecedingTaxableYearEndsNewestFirst : List Date
  deriving Repr, ToJson, FromJson

def disclosedPeriods (x : Disclosure) (s : Date) : Bool :=
  let p := x.application
  let ys := x.sixPrecedingTaxableYearEndsNewestFirst
  s.valid && p.entered.valid && p.entered.year ≥ 2018 &&
  p.queriedYearStart.valid && p.queriedYearStart.year ≥ 1997 && p.queriedYearEnd.valid &&
  p.queriedYearStart.stamp ≤ p.queriedYearEnd.stamp &&
  ys.length == 6 && ys.all (fun d => d.valid && d.stamp < s.stamp) &&
  (ys.zip ys.tail).all (fun (a,b) => b.stamp < a.stamp) &&
  (!x.everyPriorFTBReturnReliesSolelyOnPart11 || p.activity.entityOrPredecessorEverFiled) &&
  !(StateProcedureLaw.hasTrustInterest p && p.nonresidentAllSixPrecedingYears &&
    ys.contains p.queriedYearEnd && p.queriedYearResidentAndRequiredToFile)

def omitSolePart11Returns (x : Disclosure) : ApplicantProfile :=
  let p := x.application
  if x.everyPriorFTBReturnReliesSolelyOnPart11 then
    {p with activity := {p.activity with entityOrPredecessorEverFiled := false}}
  else p

structure DisclosureStatus where
  entityQualified : Bool
  queriedRoleQualified : Bool
  beneficiaryInterestNoncontingentForYear : Option Bool
  jointRequestPassesRecentYearAndSourceTests : Bool
  deriving Repr, ToJson, DecidableEq

def disclosureStatus (ends : List Date) (p : ApplicantProfile) : DisclosureStatus :=
  let entity := Disputes.admitted (StateProcedureLaw.activityHistory p.activity)
  let interest := if p.activity.kind == .trust && StateProcedureLaw.hasTrustInterest p then
    some (p.role == .fixedBeneficiary || p.distributionToBeneficiaryThisYear) else none
  ⟨entity,eligibleApplicant p,interest,entity && ends.contains p.queriedYearEnd && recentWaivableSource p⟩

def statusLaw (ends : List Date) (p : ApplicantProfile) (v : DisclosureStatus) : Prop :=
  (v.entityQualified ↔ qualifiedEntity p.activity) ∧ (v.queriedRoleQualified ↔ definedRole p) ∧
  v.beneficiaryInterestNoncontingentForYear =
    (if p.activity.kind = .trust ∧ (p.role = .fixedBeneficiary ∨ p.role = .contingentBeneficiary) then
      some (decide (p.distributionToBeneficiaryThisYear = true ∨ p.role = .fixedBeneficiary)) else none) ∧
  (v.jointRequestPassesRecentYearAndSourceTests ↔
    sourceUnder19192 p ∧ p.queriedYearEnd ∈ ends ∧ qualifiedEntity p.activity)

theorem status_agrees (ends : List Date) (p : ApplicantProfile) (v : DisclosureStatus) :
    disclosureStatus ends p = v ↔ statusLaw ends p v := by
  rcases v with ⟨a,b,i,c⟩
  unfold disclosureStatus statusLaw
  simp only [DisclosureStatus.mk.injEq]
  rw [bool_equivalence _ a,bool_equivalence _ b,bool_equivalence _ c]
  simp [role_agrees,entity_agrees,source_agrees,StateProcedureLaw.hasTrustInterest]
  grind

inductive DisclosureEffect where
  | sameUnderEitherReading (signedByFTB : Date) (result : DisclosureStatus)
  | dependsOn23011Reference (signedByFTB : Date) (underNamedPart11 disregardingPart11OnlyFilings : DisclosureStatus)
  deriving Repr, ToJson, DecidableEq

def missingDisclosure := "核实授权签字、协议日期、六个紧接在前的课税年度、居民身份及既往申报的法律依据。"

def disclosureRun (x : Disclosure) : Outcome DisclosureEffect :=
  match x.application.signedByAuthorizedFTBPerson with
  | none => .needs missingDisclosure
  | some s =>
    if !disclosedPeriods x s then .needs missingDisclosure
    else
      let named := disclosureStatus x.sixPrecedingTaxableYearEndsNewestFirst x.application
      let other := disclosureStatus x.sixPrecedingTaxableYearEndsNewestFirst (omitSolePart11Returns x)
      if named = other then .ordinary (.sameUnderEitherReading s named)
      else .special (.dependsOn23011Reference s named other)

def disclosureLaw (x : Disclosure) (y : Outcome DisclosureEffect) : Prop :=
  let years := x.sixPrecedingTaxableYearEndsNewestFirst
  let signed := fun s => x.application.signedByAuthorizedFTBPerson = some s ∧ disclosedPeriods x s = true
  (¬(∃ s, signed s) ∧ y = .needs missingDisclosure) ∨
  (∃ s a b, signed s ∧ statusLaw years x.application a ∧ statusLaw years (omitSolePart11Returns x) b ∧
    ((a = b ∧ y = .ordinary (.sameUnderEitherReading s a)) ∨
     (a ≠ b ∧ y = .special (.dependsOn23011Reference s a b))))

theorem disclosure_agrees (x : Disclosure) (y : Outcome DisclosureEffect) :
    disclosureRun x = y ↔ disclosureLaw x y := by
  cases h : x.application.signedByAuthorizedFTBPerson <;>
    simp [disclosureRun,disclosureLaw,h,←status_agrees] <;> grind

def priorCorporateReturn : Disclosure :=
  let p := StateProcedureLaw.warehouseMember
  ⟨{p with role := .entity, activity := {p.activity with kind := .corporation23038, entityOrPredecessorEverFiled := true}},
   true,[⟨2025,12,31⟩,⟨2024,12,31⟩,⟨2023,12,31⟩,⟨2022,12,31⟩,⟨2021,12,31⟩,⟨2020,12,31⟩]⟩

def disclosure : Rule := rule disclosureLaw disclosureRun disclosure_agrees
  {priorCorporateReturn with everyPriorFTBReturnReliesSolelyOnPart11 := false}

theorem only_part11_history_can_change_result (x : Disclosure) (r : DisclosureEffect)
    (h : disclosureRun x = .special r) : x.everyPriorFTBReturnReliesSolelyOnPart11 = true := by
  cases sole : x.everyPriorFTBReturnReliesSolelyOnPart11
  · cases signed : x.application.signedByAuthorizedFTBPerson <;>
      simp [disclosureRun,signed,omitSolePart11Returns,sole] at h
    grind
  · rfl

theorem prior_part_and_independent_inquiry :
    let x := priorCorporateReturn
    let signed := Date.mk 2026 4 28
    let excluded := DisclosureStatus.mk false false none false
    disclosureRun x = .special (.dependsOn23011Reference signed excluded ⟨true,true,none,true⟩) ∧
    disclosureRun {x with everyPriorFTBReturnReliesSolelyOnPart11 := false} =
      .ordinary (.sameUnderEitherReading signed excluded) ∧
    disclosureRun {x with application := {x.application with
      activity := {x.application.activity with entityOrPredecessorFTBInquiry := true}}} =
      .ordinary (.sameUnderEitherReading signed excluded) := by decide +kernel

theorem personal_member_bar_and_trust_distribution :
    let ys := priorCorporateReturn.sixPrecedingTaxableYearEndsNewestFirst
    let p := StateProcedureLaw.warehouseMember
    let b := {p with role := .contingentBeneficiary, activity := {p.activity with kind := .trust},
                     nonresidentAllSixPrecedingYears := true, queriedYearResidentAndRequiredToFile := false,
                     distributionToBeneficiaryThisYear := true, itemIncomeFromCalifornia := false}
    disclosureStatus ys p = ⟨true,true,none,false⟩ ∧
    disclosureStatus ys {p with holder := .corporation} = ⟨true,true,none,true⟩ ∧
    disclosureStatus ys b = ⟨true,true,some true,true⟩ ∧
    disclosureStatus ys {b with itemIncomeFromApplyingEntity := false} = ⟨true,true,some true,false⟩ := by decide +kernel

/- RTC §45652. All records concern one integrated-waste fee overpayment.
   Approval in time or a timely claim suffices without a waiver. -/

inductive ArticleTwoDetermination where
  | absent | notYetFinal | becameFinal (on : Date)
  deriving Repr, ToJson, FromJson, DecidableEq

structure FeeClaim where
  filedWithCDTFA : Date
  requestsCredit : Bool
  inWriting : Bool
  specificGrounds : Bool
  signedByPayerOrAuthorizedAgent : Bool
  periodGiven : Bool
  knownAmountMissing : Bool
  contactInformationGiven : Bool
  deriving Repr, ToJson, FromJson

structure FeeConsent where
  periodEnd : Date
  form : WrittenAssent
  made : Date
  firstExpiredDay : Date
  btfdAcceptanceOfIssuanceExtension : Option Date
  deriving Repr, ToJson, FromJson

structure WasteFee where
  account : Account
  collection : CollectionEvent
  collectedCents : Nat
  lawfullyOwedCents : Nat
  periodEnd : Date
  paymentDue : Date
  overpaid : Date
  under45201 : ArticleTwoDetermination
  approval : Date
  credit : Bool
  claimsForThisOverpayment : List FeeClaim
  disability : ReturnsAndCollectionLaw.History
  legalHolidays : List Date
  noticePeriodOrigin45202 : Date
  returnFiled : Option Date
  fraudOrIntentToEvade : Bool
  consentsToLaterServiceForSamePayer : List FeeConsent
  deriving Repr, ToJson, FromJson

def underlyingDates (x : WasteFee) : Bool :=
  x.periodEnd.valid && x.periodEnd.year ≥ 2002 && x.paymentDue.valid && x.approval.valid &&
  x.periodEnd.stamp < x.paymentDue.stamp &&
  x.overpaid.valid && x.overpaid.stamp ≤ x.approval.stamp &&
  x.disability.usable && !x.disability.alreadyBarredWhenActTookEffect && x.legalHolidays.all Date.valid &&
  x.claimsForThisOverpayment.all (fun c => c.filedWithCDTFA.valid && x.overpaid.stamp ≤ c.filedWithCDTFA.stamp) &&
  match x.under45201 with
  | .becameFinal d => d.valid && d.stamp ≤ x.approval.stamp
  | _ => true

/-- Ascending distinct §45652.1 days. A later incapacity cannot restart an expired period. -/
def suspendedEnd (last : Nat) : List Nat → Nat
  | [] => last
  | d :: ds => if d ≤ last then suspendedEnd (last + 1) ds else last

theorem suspension_only_extends (last : Nat) (days : List Nat) :
    last ≤ suspendedEnd last days := by
  induction days generalizing last with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    simp only [suspendedEnd]
    split
    · exact Nat.le_trans (Nat.le_succ last) (ih _)
    · exact Nat.le_refl _

def pausedDays (x : WasteFee) (start : Date) :=
  let h := x.disability
  let counted := ReturnsAndCollectionLaw.withinClaim h (civilDay start + 1) (civilDay x.approval + 1)
  ReturnsAndCollectionLaw.paused .californiaSales h counted

def feePeriodEnd (x : WasteFee) (start : Date) (months : Nat) : Option Date := do
  let normal := Procedure.months start months
  let stopped := pausedDays x start
  let limit := suspendedEnd (civilDay normal) stopped
  let extended := Statute.plusDays (limit - civilDay normal) normal
  let next ← Returns.following extended x.legalHolidays
  guard (!stopped.any (fun d => limit < d && d ≤ civilDay next))
  return next

def finalityPeriod (x : WasteFee) (fallback : Date) :=
  match x.under45201 with
  | .becameFinal d => feePeriodEnd x d 6
  | _ => some fallback

def observedLimit (x : WasteFee) : Option Date := do
  let a ← feePeriodEnd x x.paymentDue 36
  let b ← feePeriodEnd x x.overpaid 6
  let c ← finalityPeriod x b
  return Procedure.later (Procedure.later a (some b)) (some c)

def latestPeriod (x : WasteFee) (e : Date) : Prop :=
  ∃ due paid final interim,
    feePeriodEnd x x.paymentDue (3*12) = some due ∧ feePeriodEnd x x.overpaid 6 = some paid ∧
    finalityPeriod x paid = some final ∧ laterTerm due paid interim ∧ laterTerm interim final e

theorem latest_agrees (x : WasteFee) (d : Date) :
    observedLimit x = some d ↔ latestPeriod x d := by
  simp [observedLimit,latestPeriod,←laterTerm_agrees,Option.bind_eq_some_iff]

def filedBefore (x : WasteFee) (exclusiveStamp : Nat) : Bool :=
  x.claimsForThisOverpayment.any fun c =>
    c.requestsCredit == x.credit && c.inWriting && c.specificGrounds &&
    (x.credit || (c.signedByPayerOrAuthorizedAgent && c.periodGiven && !c.knownAmountMissing &&
      c.contactInformationGiven)) &&
    c.filedWithCDTFA.stamp ≤ x.approval.stamp && c.filedWithCDTFA.stamp < exclusiveStamp

def supportedClaim (x : WasteFee) (expiry : Nat) : Prop :=
  ∃ c ∈ x.claimsForThisOverpayment, c.filedWithCDTFA.stamp < expiry ∧
    (¬x.credit → c.periodGiven ∧ ¬c.knownAmountMissing ∧ c.contactInformationGiven ∧
      c.signedByPayerOrAuthorizedAgent) ∧
    x.approval.stamp ≥ c.filedWithCDTFA.stamp ∧ x.credit = c.requestsCredit ∧ c.specificGrounds ∧ c.inWriting

theorem claim_agrees (x : WasteFee) (t : Nat) : filedBefore x t = true ↔ supportedClaim x t := by
  simp [filedBefore,supportedClaim]
  grind

def recordsForPeriod (x : WasteFee) :=
  x.consentsToLaterServiceForSamePayer.filter fun c =>
    c.periodEnd == x.periodEnd && c.made.stamp ≤ x.approval.stamp

def comparedAssents (x : WasteFee) :=
  orderExtensions ((recordsForPeriod x).map fun c =>
    WrittenExtension.mk c.form c.made.stamp c.firstExpiredDay.stamp)

def acceptedIssuanceAssents (x : WasteFee) :=
  orderExtensions ((recordsForPeriod x).filterMap fun c => do
    let d ← c.btfdAcceptanceOfIssuanceExtension
    guard (d.valid && c.made.stamp ≤ d.stamp && d.stamp ≤ x.approval.stamp)
    return WrittenExtension.mk c.form d.stamp c.firstExpiredDay.stamp)

def suspensionBegan (x : WasteFee) (start : Date) (months : Nat) :=
  (pausedDays x start).any (· ≤ civilDay (Procedure.months start months))

theorem suspensionBegan_iff (x : WasteFee) (start : Date) (months : Nat) :
    suspensionBegan x start months = true ↔
    ∃ d, civilDay start < d ∧ d ≤ civilDay (Procedure.months start months) ∧ d ≤ civilDay x.approval ∧
      x.disability.coveredIndividual ∧ ¬x.disability.alreadyBarredWhenActTookEffect ∧
      (∃ i ∈ x.disability.unable, ReturnsAndCollectionLaw.qualifying .californiaSales i ∧ i.days.contains d) ∧
      ∀ a ∈ x.disability.spouseOrOtherAuthority, ¬a.contains d := by
  simp only [suspensionBegan,pausedDays,List.any_eq_true,ReturnsAndCollectionLaw.all_eligible_days]
  simp only [ReturnsAndCollectionLaw.day_iff,decide_eq_true_eq]
  grind

def potential35034h (x : WasteFee) : Bool :=
  suspensionBegan x x.paymentDue 36 || suspensionBegan x x.overpaid 6 ||
    match x.under45201 with
    | .becameFinal d => suspensionBegan x d 6
    | _ => false

def noticeExpiry (x : WasteFee) : Option Nat := do
  let n := { ordinaryAssessment .waste with
    periodEnd := x.periodEnd, filed := x.returnFiled, statutoryPaymentOrReturnDue := x.noticePeriodOrigin45202 }
  guard (datesConsistent n && !x.fraudOrIntentToEvade &&
    x.returnFiled.all (fun d => d.stamp ≤ x.approval.stamp) &&
    (recordsForPeriod x).all (fun c => c.made.valid && c.firstExpiredDay.valid))
  let through ← Returns.following (regularNoticeEnd .waste n) x.legalHolidays
  return (Statute.plusDays 1 through).stamp

inductive FeeEffect where
  | mustApproveUnder45652_2 (cents : Nat) (lastClaimDate : Date)
  | approvalWithinPeriod (throughAtLeast : Date)
  | preservedByClaim (throughAtLeast : Date)
  | timeBarOnSubmittedRecord (through : Date)
  | onlyIf45203Satisfies45204 (credit : Bool) (ordinaryThrough : Date) (serviceFirstExpiredDayStamp : Nat)
  | refundClaimTimelyUnder35034gApprovalConditionalOn45203
      (ordinaryThrough : Date) (acceptedFirstExpiredDayStamp : Nat)
  deriving Repr, ToJson, DecidableEq

def missingNotice := "核实§45202原送达期限、欺诈或逃避及§45203书面展期的实际期间。"
def missingFee := "核实付款、申请、§45652.3 后续付款、欠额终局日期，以及失能暂停与假日顺延是否重叠。"

def waiverEffect (x : WasteFee) (through : Date) (base last : Nat) : FeeEffect :=
  let e := consentExpiry true base base (acceptedIssuanceAssents x)
  if !x.credit && !potential35034h x && base < e && filedBefore x e then
    .refundClaimTimelyUnder35034gApprovalConditionalOn45203 through e
  else .onlyIf45203Satisfies45204 x.credit through last

def waiverResult (x : WasteFee) (through : Date) (base last : Nat) (r : FeeEffect) : Prop :=
  ∃ e, agreementHistory true base base (acceptedIssuanceAssents x) e ∧
    let accepted := supportedClaim x e ∧ e > base ∧ ¬potential35034h x ∧ ¬x.credit
    (accepted ∧ r = .refundClaimTimelyUnder35034gApprovalConditionalOn45203 through e) ∨
    (¬accepted ∧ r = .onlyIf45203Satisfies45204 x.credit through last)

theorem waiverEffect_agrees (x : WasteFee) (d : Date) (base last : Nat) (r : FeeEffect) :
    waiverEffect x d base last = r ↔ waiverResult x d base last r := by
  simp [waiverEffect,waiverResult,←consentExpiry_agrees,←claim_agrees]
  grind

def waiverRun (x : WasteFee) (through : Date) : Outcome FeeEffect :=
  let closed := Outcome.ordinary (FeeEffect.timeBarOnSubmittedRecord through)
  if (recordsForPeriod x).isEmpty || (!x.credit && !filedBefore x (x.approval.stamp + 1)) then closed
  else match noticeExpiry x with
  | none => .needs missingNotice
  | some base =>
    let last := consentExpiry true base base (comparedAssents x)
    if base < last && (x.credit || filedBefore x last) then
      .special (waiverEffect x through base last)
    else closed

def waiverLaw (x : WasteFee) (through : Date) (y : Outcome FeeEffect) : Prop :=
  let relevant := (x.credit = true ∨ supportedClaim x (x.approval.stamp + 1)) ∧ recordsForPeriod x ≠ []
  let closed := y = .ordinary (.timeBarOnSubmittedRecord through)
  (¬relevant ∧ closed) ∨
  (relevant ∧ noticeExpiry x = none ∧ y = .needs missingNotice) ∨
  (relevant ∧ ∃ first last, noticeExpiry x = some first ∧
    agreementHistory true first first (comparedAssents x) last ∧
    ((first < last ∧ (x.credit ∨ supportedClaim x last) ∧
      ∃ e, waiverResult x through first last e ∧ y = .special e) ∨
     ((last ≤ first ∨ (¬x.credit ∧ ¬supportedClaim x last)) ∧ closed)))

theorem waiver_agrees (x : WasteFee) (through : Date) (y : Outcome FeeEffect) :
    waiverRun x through = y ↔ waiverLaw x through y := by
  cases h : noticeExpiry x <;>
    simp [waiverRun,waiverLaw,h,←claim_agrees,←consentExpiry_agrees,←waiverEffect_agrees] <;> grind

def regularWasteRun (x : WasteFee) : Outcome FeeEffect :=
  match observedLimit x with
  | none => .needs missingFee
  | some d =>
    if x.approval.stamp ≤ d.stamp then .ordinary (.approvalWithinPeriod d)
    else if filedBefore x (d.stamp + 1) then .ordinary (.preservedByClaim d)
    else if x.under45201 == .notYetFinal then .needs missingFee
    else waiverRun x d

def regularWasteLaw (x : WasteFee) (y : Outcome FeeEffect) : Prop :=
  (¬(∃ d, latestPeriod x d) ∧ y = .needs missingFee) ∨
  (∃ d, latestPeriod x d ∧
    ((d.stamp ≥ x.approval.stamp ∧ y = .ordinary (.approvalWithinPeriod d)) ∨
     (d.stamp < x.approval.stamp ∧
      ((supportedClaim x (d.stamp+1) ∧ y = .ordinary (.preservedByClaim d)) ∨
       (¬supportedClaim x (d.stamp+1) ∧
        ((x.under45201 = .notYetFinal ∧ y = .needs missingFee) ∨
         (x.under45201 ≠ .notYetFinal ∧ waiverLaw x d y)))))))

theorem regularWaste_agrees (x : WasteFee) (y : Outcome FeeEffect) :
    regularWasteRun x = y ↔ regularWasteLaw x y := by
  cases h : observedLimit x <;>
    simp [regularWasteRun,regularWasteLaw,h,←latest_agrees,←claim_agrees,←waiver_agrees] <;> grind

def wasteRun (x : WasteFee) : Outcome FeeEffect :=
  if x.account != .waste || x.collectedCents ≤ x.lawfullyOwedCents then .outside
  else if !underlyingDates x then .needs missingFee
  else if x.credit || x.collection == .voluntary then regularWasteRun x
  else match Returns.following (Procedure.months x.overpaid 36) x.legalHolidays with
  | none => .needs missingFee
  | some last =>
    if filedBefore x (last.stamp+1) then
      .ordinary (.mustApproveUnder45652_2 (x.collectedCents-x.lawfullyOwedCents) last)
    else regularWasteRun x

def wasteLaw (x : WasteFee) (y : Outcome FeeEffect) : Prop :=
  let excess := x.lawfullyOwedCents < x.collectedCents ∧ x.account = .waste
  let enforced := ¬x.credit ∧ x.collection ≠ .voluntary
  let due := Returns.following (Procedure.months x.overpaid (3*12)) x.legalHolidays
  (¬excess ∧ y = .outside) ∨
  (excess ∧
    ((¬underlyingDates x ∧ y = .needs missingFee) ∨
     (underlyingDates x ∧
       ((¬enforced ∧ regularWasteLaw x y) ∨
        (enforced ∧ due = none ∧ y = .needs missingFee) ∨
        (enforced ∧ ∃ last, due = some last ∧
          ((supportedClaim x (last.stamp+1) ∧
            y = .ordinary (.mustApproveUnder45652_2 (x.collectedCents-x.lawfullyOwedCents) last)) ∨
           (¬supportedClaim x (last.stamp+1) ∧ regularWasteLaw x y)))))))

theorem waste_agrees (x : WasteFee) (y : Outcome FeeEffect) : wasteRun x = y ↔ wasteLaw x y := by
  cases h : Returns.following (Procedure.months x.overpaid 36) x.legalHolidays <;>
    simp [wasteRun,wasteLaw,h,←regularWaste_agrees,←claim_agrees] <;> grind

def completeClaim (d : Date) : FeeClaim := ⟨d,false,true,true,true,true,false,true⟩

def springFee : WasteFee :=
  ⟨.waste,.voluntary,325000,312000,⟨2022,3,31⟩,⟨2022,4,25⟩,⟨2022,4,25⟩,.absent,⟨2025,10,14⟩,false,
   [completeClaim ⟨2025,9,30⟩],⟨false,false,[],[]⟩,[],⟨2022,4,25⟩,some ⟨2022,4,25⟩,false,
   [⟨⟨2022,3,31⟩,.partyConsent,⟨2025,4,25⟩,⟨2025,10,1⟩,some ⟨2025,4,25⟩⟩]⟩

def waste : Rule := rule wasteLaw wasteRun waste_agrees springFee

theorem waiver_refund_filing_and_credit :
    let through := Date.mk 2025 4 25
    wasteRun springFee = .special (.refundClaimTimelyUnder35034gApprovalConditionalOn45203 through 20251001) ∧
    wasteRun {springFee with claimsForThisOverpayment := [completeClaim ⟨2025,10,1⟩]} =
      .ordinary (.timeBarOnSubmittedRecord through) ∧
    wasteRun {springFee with consentsToLaterServiceForSamePayer :=
      [⟨⟨2022,3,31⟩,.partyConsent,⟨2025,4,25⟩,⟨2025,10,1⟩,none⟩]} =
      .special (.onlyIf45203Satisfies45204 false through 20251001) ∧
    wasteRun {springFee with claimsForThisOverpayment := []} = .ordinary (.timeBarOnSubmittedRecord through) ∧
    wasteRun {springFee with credit := true, claimsForThisOverpayment := []} =
      .special (.onlyIf45203Satisfies45204 true through 20251001) := by decide +kernel

theorem timely_claim_and_later_finality :
    let through := Date.mk 2025 4 25
    wasteRun {springFee with claimsForThisOverpayment := [completeClaim through]} =
      .ordinary (.preservedByClaim through) ∧
    wasteRun {springFee with claimsForThisOverpayment := [{completeClaim through with specificGrounds := false}]} =
      .ordinary (.timeBarOnSubmittedRecord through) ∧
    wasteRun {springFee with under45201 := .notYetFinal} = .needs missingFee ∧
    wasteRun {springFee with under45201 := .becameFinal ⟨2025,4,30⟩} =
      .ordinary (.approvalWithinPeriod ⟨2025,10,30⟩) := by decide +kernel

theorem enforcement_survives_the_notice_dispute :
    wasteRun {springFee with collection := .lien, overpaid := ⟨2022,9,30⟩} =
      .ordinary (.mustApproveUnder45652_2 13000 ⟨2025,9,30⟩) ∧
    wasteRun {springFee with collection := .voluntary, overpaid := ⟨2022,9,30⟩} =
      .special (.refundClaimTimelyUnder35034gApprovalConditionalOn45203 ⟨2025,4,25⟩ 20251001) := by decide +kernel

theorem suspended_friday_and_authorized_representative :
    let d := civilDay ⟨2025,4,25⟩
    let one := ReturnsAndCollectionLaw.Days.mk d (d+1)
    let h := ReturnsAndCollectionLaw.History.mk true false [⟨one,true,true,0,0,false,false,true⟩] []
    let q := {springFee with claimsForThisOverpayment := [completeClaim ⟨2025,4,28⟩],
                             disability := h, consentsToLaterServiceForSamePayer := []}
    wasteRun q = .ordinary (.preservedByClaim ⟨2025,4,28⟩) ∧
    wasteRun {q with disability := {h with spouseOrOtherAuthority := [one]}} =
      .ordinary (.timeBarOnSubmittedRecord ⟨2025,4,25⟩) := by decide +kernel

theorem waiver_excludes_only_relevant_disability :
    let onset := civilDay ⟨2025,4,25⟩
    let one := ReturnsAndCollectionLaw.Days.mk onset (onset+1)
    let late := ReturnsAndCollectionLaw.Days.mk (onset+1) (onset+2)
    let i := ReturnsAndCollectionLaw.Incapacity.mk one true true 0 0 false false true
    let timely := Outcome.special (FeeEffect.refundClaimTimelyUnder35034gApprovalConditionalOn45203
      ⟨2025,4,25⟩ 20251001)
    wasteRun {springFee with disability := ⟨true,false,[i],[one]⟩} = timely ∧
    wasteRun {springFee with disability := ⟨true,false,[{i with days := late}],[]⟩} = timely ∧
    wasteRun {springFee with disability := ⟨true,false,[i],[]⟩} =
      .special (.onlyIf45203Satisfies45204 false ⟨2025,4,28⟩ 20251001) := by decide +kernel

end TaxLaw.CheckCalifornia.CitationDisputes
