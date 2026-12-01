import TaxLaw.CheckCaliforniaHazardousNotice
import TaxLaw.Home

namespace TaxLaw.CheckCalifornia.Amendment
open Lean StatutoryCheck California


structure ProductEvidence where
  day : Date
  containsOrClaimsCannabinoidIncludingSynthetic : Bool
  evidenceCompliesWithHsc111920AndRules : Bool
  evidenceOfIndustrialHemp11018_5 : Bool
  deriving Repr, ToJson, FromJson

def presumed34016 (x : ProductEvidence) : Bool :=
  x.day.year ≥ 2026 && x.containsOrClaimsCannabinoidIncludingSynthetic &&
    !(x.evidenceCompliesWithHsc111920AndRules || x.evidenceOfIndustrialHemp11018_5)

def unrebutted (x : ProductEvidence) : Prop :=
  x.containsOrClaimsCannabinoidIncludingSynthetic ∧ ¬x.evidenceOfIndustrialHemp11018_5 ∧
    ¬x.evidenceCompliesWithHsc111920AndRules ∧ 2026 ≤ x.day.year

theorem presumption_agrees (x : ProductEvidence) : presumed34016 x ↔ unrebutted x := by
  simp [presumed34016,unrebutted]; grind

structure CannabisInspection where
  product : ProductEvidence
  peaceOfficerOrDepartmentEmployee830_11a6 : Bool
  credentialsPresented : Bool
  placeOfSaleCultivationOrStorage : Bool
  siteOfTaxEvasionEvidence : Bool
  unlawfulSymbolArticleSoldOrStored : Bool
  reasonableMannerAndHour : Bool
  hoursSinceLastInspection : Option Nat
  refusedOrFailedToAllow : Bool
  independentlyCannabisOrProduct : Bool
  personPossessesStoresOwnsOrMadeRetailSale : Bool
  insecurePackaging : Bool
  unlicensedPerson34015_1a1 : Bool
  traceOmission34015_1b : Bool
  heldStoredOfferedOrSoldByUnlicensedPersonOrAtUnlicensedPremises : Bool
  articleViolates26031_6 : Bool
  articleHasUniversalSymbol : Bool
  articleHasLikenessOrSimulation : Bool
  falseOrFraudulentReport : Bool
  otherPartViolationWithoutDifferentPenalty : Bool
  deriving Repr, ToJson, FromJson

def authorizedEntry (x : CannabisInspection) : Bool :=
  x.peaceOfficerOrDepartmentEmployee830_11a6 && x.credentialsPresented && x.reasonableMannerAndHour &&
    (x.placeOfSaleCultivationOrStorage || x.siteOfTaxEvasionEvidence || x.unlawfulSymbolArticleSoldOrStored) &&
    x.hoursSinceLastInspection.all (· ≥ 24)

def licensedInspection (x : CannabisInspection) : Prop :=
  (∀ n, x.hoursSinceLastInspection = some n → 24 ≤ n) ∧ x.credentialsPresented ∧
  (x.unlawfulSymbolArticleSoldOrStored ∨ x.siteOfTaxEvasionEvidence ∨ x.placeOfSaleCultivationOrStorage) ∧
  x.peaceOfficerOrDepartmentEmployee830_11a6 ∧ x.reasonableMannerAndHour

theorem entry_agrees (x : CannabisInspection) : authorizedEntry x ↔ licensedInspection x := by
  unfold authorizedEntry licensedInspection
  cases x.hoursSinceLastInspection <;> simp <;> grind

def subjectToSeizure (x : CannabisInspection) : Bool :=
  let assumed := presumed34016 x.product
  x.personPossessesStoresOwnsOrMadeRetailSale && (x.independentlyCannabisOrProduct || assumed) &&
    (x.insecurePackaging || x.unlicensedPerson34015_1a1 || x.traceOmission34015_1b ||
      (assumed && x.heldStoredOfferedOrSoldByUnlicensedPersonOrAtUnlicensedPremises))

def seizeProduct (x : CannabisInspection) : Prop :=
  x.personPossessesStoresOwnsOrMadeRetailSale ∧
   ((unrebutted x.product ∧ x.heldStoredOfferedOrSoldByUnlicensedPersonOrAtUnlicensedPremises) ∨
    ((x.traceOmission34015_1b ∨ x.unlicensedPerson34015_1a1 ∨ x.insecurePackaging) ∧
       (unrebutted x.product ∨ x.independentlyCannabisOrProduct)))

theorem seizure_agrees (x : CannabisInspection) : subjectToSeizure x ↔ seizeProduct x := by
  simp [subjectToSeizure,seizeProduct,←presumption_agrees]; grind

structure CannabisEnforcement where
  entryAuthorized : Bool
  denialMisdemeanorUpTo5000DollarsAndOrYear : Bool
  agencyMaySeizeProduct : Bool
  departmentMaySeizeArticle : Bool
  reportMisdemeanorUpTo1000Dollars : Bool
  residualMisdemeanor : Bool
  deriving Repr, ToJson, DecidableEq

def enforcement (x : CannabisInspection) : CannabisEnforcement :=
  let entry := authorizedEntry x
  ⟨entry,entry && x.refusedOrFailedToAllow,subjectToSeizure x,
    x.articleViolates26031_6 && (x.articleHasUniversalSymbol ||
      (x.product.day.year ≥ 2026 && x.articleHasLikenessOrSimulation)),
    x.falseOrFraudulentReport,x.otherPartViolationWithoutDifferentPenalty⟩

def enforcementBasis (x : CannabisInspection) (a : CannabisEnforcement) : Prop :=
  (a.entryAuthorized ↔ licensedInspection x) ∧
  (a.denialMisdemeanorUpTo5000DollarsAndOrYear ↔ x.refusedOrFailedToAllow ∧ a.entryAuthorized) ∧
  (a.agencyMaySeizeProduct ↔ seizeProduct x) ∧
  (a.departmentMaySeizeArticle ↔ ((x.articleHasLikenessOrSimulation ∧ 2026 ≤ x.product.day.year) ∨
    x.articleHasUniversalSymbol) ∧ x.articleViolates26031_6) ∧
  a.reportMisdemeanorUpTo1000Dollars = x.falseOrFraudulentReport ∧
  a.residualMisdemeanor = x.otherPartViolationWithoutDifferentPenalty

def inspectionRun (x : CannabisInspection) : Outcome CannabisEnforcement :=
  recordWhen (x.product.day.year == 2025 || x.product.day.year == 2026) x.product.day.valid
    "Check the date of inspection or seizure." (enforcement x)

def inspectionLaw (x : CannabisInspection) : Outcome CannabisEnforcement → Prop :=
  recordLaw (2025 ≤ x.product.day.year ∧ x.product.day.year < 2027) x.product.day.valid
    "Check the date of inspection or seizure." (enforcementBasis x)

theorem inspection_agrees (x : CannabisInspection) (y : Outcome CannabisEnforcement) :
    inspectionRun x = y ↔ inspectionLaw x y := by
  apply record_agrees
  · simp; omega
  · rfl
  · rintro ⟨a,b,c,d,e,f⟩
    simp only [enforcement,enforcementBasis,CannabisEnforcement.mk.injEq,←entry_agrees,←seizure_agrees]
    rw [bool_equivalence _ a,bool_equivalence _ b,bool_equivalence _ c,bool_equivalence _ d]
    simp
    grind

def siteVisit : CannabisInspection :=
  ⟨⟨⟨2025,12,31⟩,true,false,false⟩,true,true,true,false,false,true,some 24,false,false,
    true,false,false,false,true,true,false,true,false,false⟩

def inspectCannabis : Rule := rule inspectionLaw inspectionRun inspection_agrees siteVisit

theorem different_year_and_hemp_evidence :
    inspectionRun siteVisit = .ordinary ⟨true,false,false,false,false,false⟩ ∧
    inspectionRun {siteVisit with product := ⟨⟨2026,1,1⟩,true,false,false⟩} =
      .ordinary ⟨true,false,true,true,false,false⟩ ∧
    inspectionRun {siteVisit with product := ⟨⟨2026,1,1⟩,true,false,true⟩,hoursSinceLastInspection := some 23} =
      .ordinary ⟨false,false,false,true,false,false⟩ := by decide +kernel

structure PresumptiveSale where
  evidence : ProductEvidence
  separatePresumptionUnderBpc22980_6 : Bool
  heldForSaleSoldOrOfferedInCalifornia : Bool
  cdtfaBestEstimateGrossReceiptsCents : Nat
  publishedRateInQuarterPercentPoints : Option Nat
  seekingPenaltyRelief : Bool
  signedMaterialFactKnownFalseInReliefStatement : Bool
  partTaxOutstandingAndAgencyBelievesDelayJeopardizesCollection : Bool
  deriving Repr, ToJson, FromJson

def presumptiveCharge (x : PresumptiveSale) : Bool :=
  x.evidence.day.year ≥ 2028 && x.heldForSaleSoldOrOfferedInCalifornia &&
    (presumed34016 x.evidence || x.separatePresumptionUnderBpc22980_6)

def buyerTreatment (x : PresumptiveSale) : Prop :=
  (x.separatePresumptionUnderBpc22980_6 ∨ unrebutted x.evidence) ∧
    x.heldForSaleSoldOrOfferedInCalifornia ∧ 2028 ≤ x.evidence.day.year

theorem buyer_agrees (x : PresumptiveSale) : presumptiveCharge x ↔ buyerTreatment x := by
  simp [presumptiveCharge,buyerTreatment,←presumption_agrees]; grind

def quarterRate (x : PresumptiveSale) : Nat :=
  if x.evidence.day.stamp < 20280701 then 60 else x.publishedRateInQuarterPercentPoints.getD 0

structure ImmediateExcise where
  immediateAssessmentAndNotice : Bool
  taxCentsTimes1600 : Nat
  penaltyCentsTimes1600 : Nat
  signedFactsRequiredForRelief : Bool
  materialFalsehoodMisdemeanorUpTo1000DollarsAndOrOneYear : Bool
  mayMakeJeopardyDetermination : Bool
  deriving Repr, ToJson, DecidableEq

/-- Both monetary fields use units of 1/1600 cent to avoid rounding either tax or penalty. -/
def immediateExcise (x : PresumptiveSale) : ImmediateExcise :=
  let applies := presumptiveCharge x
  let fourth := x.cdtfaBestEstimateGrossReceiptsCents * quarterRate x
  ⟨applies,if applies then 4*fourth else 0,if applies then max fourth 80000000 else 0,
   applies && x.seekingPenaltyRelief, applies && x.signedMaterialFactKnownFalseInReliefStatement,
   x.evidence.day.year ≥ 2026 && x.partTaxOutstandingAndAgencyBelievesDelayJeopardizesCollection⟩

def exciseAmounts (x : PresumptiveSale) (a : ImmediateExcise) : Prop :=
  let fourth := quarterRate x*x.cdtfaBestEstimateGrossReceiptsCents
  (a.immediateAssessmentAndNotice ↔ buyerTreatment x) ∧
  ((a.immediateAssessmentAndNotice ∧ a.taxCentsTimes1600 = fourth*4 ∧
    a.penaltyCentsTimes1600 = max (500*100*1600) fourth) ∨
   (¬a.immediateAssessmentAndNotice ∧ a.taxCentsTimes1600 = 0 ∧
     a.penaltyCentsTimes1600 = 0)) ∧
  (a.signedFactsRequiredForRelief ↔ x.seekingPenaltyRelief ∧ a.immediateAssessmentAndNotice) ∧
  (a.materialFalsehoodMisdemeanorUpTo1000DollarsAndOrOneYear ↔
    x.signedMaterialFactKnownFalseInReliefStatement ∧ a.immediateAssessmentAndNotice) ∧
  (a.mayMakeJeopardyDetermination ↔
    x.partTaxOutstandingAndAgencyBelievesDelayJeopardizesCollection ∧ 2026 ≤ x.evidence.day.year)

def rateReview := "Supply a valid date and any operative adjusted excise rate from July 1, 2028."

def immediateRun (x : PresumptiveSale) : Outcome ImmediateExcise :=
  recordWhen (x.evidence.day.year ≥ 2025)
    (x.evidence.day.valid && (!presumptiveCharge x || (quarterRate x ≥ 60 && quarterRate x ≤ 76)))
    rateReview (immediateExcise x)

def immediateLaw (x : PresumptiveSale) : Outcome ImmediateExcise → Prop :=
  recordLaw (2025 ≤ x.evidence.day.year)
   ((buyerTreatment x → quarterRate x ≤ 76 ∧ 60 ≤ quarterRate x) ∧ x.evidence.day.valid)
    rateReview (exciseAmounts x)

theorem immediate_agrees (x : PresumptiveSale) (y : Outcome ImmediateExcise) :
    immediateRun x = y ↔ immediateLaw x y := by
  apply record_agrees
  · simp
  · simp [←buyer_agrees]; grind
  · rintro ⟨b,t,p,s,m,j⟩
    simp only [immediateExcise,ImmediateExcise.mk.injEq,exciseAmounts,←buyer_agrees]
    rw [bool_equivalence _ b,bool_equivalence _ s,bool_equivalence _ m,bool_equivalence _ j]
    cases presumptiveCharge x <;> simp <;> grind

def presumedSale (y : Nat) : PresumptiveSale := ⟨⟨⟨y,1,1⟩,true,false,false⟩,false,true,1000000,none,true,false,true⟩

def newExcise : Rule := rule immediateLaw immediateRun immediate_agrees (presumedSale 2025)

theorem new_tax_and_penalty_floor :
    immediateRun (presumedSale 2025) = .ordinary ⟨false,0,0,false,false,false⟩ ∧
    immediateRun (presumedSale 2028) = .ordinary ⟨true,240000000,80000000,true,false,true⟩ ∧
    immediateRun {(presumedSale 2028) with cdtfaBestEstimateGrossReceiptsCents := 2000000} =
      .ordinary ⟨true,480000000,120000000,true,false,true⟩ ∧
    immediateRun {(presumedSale 2028) with evidence := ⟨⟨2028,7,1⟩,true,false,false⟩} =
      .needs rateReview := by decide +kernel

end TaxLaw.CheckCalifornia.Amendment
