import TaxLaw.MarketEntries
import TaxLaw.CollegeAssets
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive CivicHolding where
  | transit | countyFair | charterCity | palmSpringsConvention | authority | venturaPort | stateCountyCity | schoolOrCommunityDistrict | stateInsuranceFund | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive SchoolCourse where
  | approvedFlightTest | liberalArts | professional | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure CivicAgency where
  owner : CivicHolding := .other
  nonprofit : Bool := false
  soleInterest : Bool := false
  onlyPublic : Bool := false
  profitOrConcessionaire : Bool := false
  withinBoundaries : Bool := false
  thirdClassCounty : Bool := false
  fairByCountyContract : Bool := false
  countyPropertyUsedForFair : Bool := false
  palmMasterReservationTrustLeaseBack : Bool := false
  palmFeeLeasedToCity : Bool := false
  conventionOrRelatedUses : Bool := false
  irrevocablePortDedication : Bool := false
  authorityDivision27Possession : Bool := false
  cityPopulation : Nat := 0
  taxPossessionCents : Nat := 0
  taxIfOwnedCents : Nat := 0
  deriving Repr, ToJson, FromJson

structure AcademicInstitution where
  program : SchoolCourse := .other
  courseMonths : Nat := 0
  incorporatedCollegeOrSeminary : Bool := false
  fullSecondaryAdmission : Bool := false
  degreeGranted : Bool := false
  scientificOrEducationalOnly : Bool := false
  noPrivateNetIncome : Bool := false
  exclusiveEducationUse : Bool := false
  deriving Repr, ToJson, FromJson

def collegiateGrade (c : AcademicInstitution) :=
  c.incorporatedCollegeOrSeminary && c.fullSecondaryAdmission && c.degreeGranted &&
    match c.program with
    | .approvedFlightTest => c.courseMonths ≥ 12
    | .liberalArts => c.courseMonths ≥ 24
    | .professional => c.courseMonths ≥ 36
    | .other => false

structure PublicAndCollegeUse where
  agency : CivicAgency := {}
  fiscalStart : Nat := 2025
  articleXIII11aException : Bool := false
  crops : Bool := false
  freePublicLibraryOrMuseum : Bool := false
  exclusivePublicSchool : Bool := false
  sponsorApprenticeshipClassUse : Bool := false
  districtEmployeeHousing : Bool := false
  division8PersonaltyCollegeOrAuthorizedAuxiliary : Bool := false
  bookstorePrimarilyCollegeOrAffiliatedNonprofit : Bool := false
  leasedEligibleProperty : Bool := false
  lessorClaimed : Bool := false
  reflectedInRent : Bool := false
  leasePaid : Bool := false
  lesseeRefundAllowed5096 : Bool := false
  taxSavingsCents : Nat := 0
  lessorTaxesPaidCents : Nat := 0
  college : Option AcademicInstitution := none
  store : Option CivicProperty.Bookstore := none
  deriving Repr, FromJson, ToJson

structure InstitutionalAssessment where
  transitOwned : Bool
  transitPrivateInterest : Bool
  fairAgency : Bool
  charterCityOwned : Bool
  charterCityInside : Bool
  conventionOwned : Bool
  portOwned : Bool
  authorityLiable : Bool
  authorityName : Option String
  authorityShortfallCents : Nat
  publicShelter : Bool
  schoolUse : Bool
  section202BeforeBookstore : Bool
  collegiate : Bool
  nonprofitCollege : Bool
  collegeBeforeBookstore : Bool
  bookBill : Option CivicProperty.BookBill
  fileReturnWithAssessor : Bool
  institutionalLease : Bool
  reduceRentCents : Nat
  refundRentCents : Nat
  directTaxRefundCents : Nat
  deriving Repr, DecidableEq, ToJson

def agencyProperty (x : PublicAndCollegeUse) : InstitutionalAssessment :=
  let a := x.agency
  let under := fun g => a.owner == g && a.nonprofit && !a.profitOrConcessionaire
  let transit := under .transit && a.soleInterest
  let fair := under .countyFair && a.fairByCountyContract
  let (charter,urban) := CivicProperty.population
    (a.cityPopulation,a.thirdClassCounty,under .charterCity && a.soleInterest,a.onlyPublic,a.withinBoundaries)
  let palm := under .palmSpringsConvention && a.soleInterest && a.conventionOrRelatedUses &&
    (a.palmMasterReservationTrustLeaseBack || a.palmFeeLeasedToCity)
  let port := under .venturaPort && a.onlyPublic && a.irrevocablePortDedication && a.withinBoundaries
  let pollution := a.owner == .authority && a.authorityDivision27Possession
  let publicHolding := a.owner == .stateCountyCity || (transit && a.onlyPublic) ||
    (fair && a.countyPropertyUsedForFair) || urban || palm || port
  let grade := x.college.any collegiateGrade
  let nonprofit := x.college.any (fun z => z.scientificOrEducationalOnly && z.noPrivateNetIncome)
  let college := grade && nonprofit && x.college.any (·.exclusiveEducationUse)
  let housing := x.districtEmployeeHousing && (publicHolding || a.owner == .schoolOrCommunityDistrict)
  let school := housing || x.exclusivePublicSchool || x.sponsorApprenticeshipClassUse ||
    x.division8PersonaltyCollegeOrAuthorizedAuxiliary
  let constitutional := !x.articleXIII11aException && !pollution &&
    (publicHolding || x.crops || x.freePublicLibraryOrMuseum || school)
  let store := (x.store.filter fun _ => x.bookstorePrimarilyCollegeOrAffiliatedNonprofit).bind
    fun z => (CivicProperty.incomeAndCeiling z).toOption
  let leased := x.leasedEligibleProperty && ((constitutional && (school || x.freePublicLibraryOrMuseum)) || college)
  let rent := if leased && x.lessorClaimed then
    CivicProperty.newRelief x.reflectedInRent x.leasePaid x.taxSavingsCents else (0,0)
  { transitOwned := transit
    transitPrivateInterest := transit && !a.onlyPublic
    fairAgency := fair
    charterCityOwned := charter
    charterCityInside := urban
    conventionOwned := palm
    portOwned := port
    authorityLiable := pollution
    authorityName := if pollution then some (if x.fiscalStart < 2026 then "California Pollution Control Financing Authority" else "Capital Programs and Climate Financing Authority") else none
    authorityShortfallCents := if pollution then a.taxIfOwnedCents-a.taxPossessionCents else 0
    publicShelter := housing
    schoolUse := school
    section202BeforeBookstore := constitutional
    collegiate := grade
    nonprofitCollege := nonprofit
    collegeBeforeBookstore := college
    bookBill := store
    fileReturnWithAssessor := store.any (·.incomeTax.federal.gross > 0)
    institutionalLease := leased
    reduceRentCents := rent.1
    refundRentCents := rent.2
    directTaxRefundCents := if leased && !x.lessorClaimed && x.lesseeRefundAllowed5096 then x.lessorTaxesPaidCents else 0 }

def applyAgencyProperty (x : PublicAndCollegeUse) := some (agencyProperty x)
def collegeBookshop (related : Bool) : PublicAndCollegeUse :=
  {college := some ⟨.liberalArts,24,true,true,true,true,true,true⟩,
   store := some (CivicProperty.oneStore related), bookstorePrimarilyCollegeOrAffiliatedNonprofit := true}

def municipalBuilding (pop : Nat) : PublicAndCollegeUse :=
  {agency := {
     owner := .charterCity, nonprofit := true, soleInterest := true, onlyPublic := true,
     withinBoundaries := true, thirdClassCounty := true, cityPopulation := pop}}

def authorityFacility (year : Nat) : PublicAndCollegeUse :=
  {fiscalStart := year, agency := {
     owner := .authority, authorityDivision27Possession := true, taxPossessionCents := 91000, taxIfOwnedCents := 106000}}

theorem city_population_strict :
    (agencyProperty (municipalBuilding 750000)).charterCityOwned = false ∧
    (agencyProperty (municipalBuilding 750001)).section202BeforeBookstore = true := by decide +kernel

theorem unrelated_store_ceiling :
    (agencyProperty (collegeBookshop false)).bookBill.map (·.maximumWholeDollarsTaxableByRatio) = some 300000 ∧
    (agencyProperty (collegeBookshop true)).bookBill.map (·.maximumWholeDollarsTaxableByRatio) = some 0 := by decide +kernel

theorem renamed_authority_shortfall :
    (agencyProperty (authorityFacility 2025)).authorityShortfallCents = 15000 ∧
    (agencyProperty (authorityFacility 2026)).authorityShortfallCents = 15000 := by decide +kernel

def civicAsset202Rows (x : PublicAndCollegeUse) : TradeRows :=
  let v := agencyProperty x
  let ok (b : Bool) := traceIf b "Applicable"
  let a := x.agency
  let taxable := cashProjection v.bookBill (·.maximumWholeDollarsTaxableByRatio)
  let portion := fractionProjection v.bookBill (fun z => (z.numerator,z.denominator))
  let income := cashProjection v.bookBill (·.numerator)

  [[ok v.section202BeforeBookstore],
   [ok x.crops],
   [ok x.freePublicLibraryOrMuseum],
   [ok v.schoolUse],
   [ok (a.owner == .stateCountyCity)],
   [ok x.sponsorApprenticeshipClassUse],
   [ok v.publicShelter],
   [taxable],
   [ok x.bookstorePrimarilyCollegeOrAffiliatedNonprofit],
   [income],
   [portion],
   [ok v.fileReturnWithAssessor]]

def civicAsset203Rows (x : PublicAndCollegeUse) : TradeRows :=
  let v := agencyProperty x
  let ok (b : Bool) := traceIf b "Applicable"
  let taxable := cashProjection v.bookBill (·.maximumWholeDollarsTaxableByRatio)
  let portion := fractionProjection v.bookBill (fun z => (z.numerator,z.denominator))
  let income := cashProjection v.bookBill (·.numerator)

  [[ok v.collegeBeforeBookstore],
   [ok v.collegiate],
   [ok v.nonprofitCollege],
   [taxable],
   [ok x.bookstorePrimarilyCollegeOrAffiliatedNonprofit],
   [income],
   [portion],
   [ok v.fileReturnWithAssessor]]

def civicAsset201_1Rows (x : PublicAndCollegeUse) : TradeRows :=
  let v := agencyProperty x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.transitOwned, ok v.transitPrivateInterest],
   [traceIf v.transitOwned "Declaratory application of Article XIII §3"]]

def civicAsset201_2Rows (x : PublicAndCollegeUse) : TradeRows :=
  let v := agencyProperty x
  let ok (b : Bool) := traceIf b "Applicable"
  let a := x.agency

  [[ok (v.fairAgency && a.countyPropertyUsedForFair)],
   [ok (a.owner == .countyFair && a.profitOrConcessionaire)]]

def civicAsset201_3Rows (x : PublicAndCollegeUse) : TradeRows :=
  let v := agencyProperty x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.charterCityOwned],
   [ok v.charterCityInside]]

def civicAsset201_4Rows (x : PublicAndCollegeUse) : TradeRows :=
  let v := agencyProperty x
  let ok (b : Bool) := traceIf b "Applicable"
  let a := x.agency

  [[ok (v.conventionOwned && a.palmMasterReservationTrustLeaseBack)],
   [ok (v.conventionOwned && a.palmFeeLeasedToCity)],
   [ok (a.owner == .palmSpringsConvention && !a.conventionOrRelatedUses)]]

def civicAsset201_5Rows (x : PublicAndCollegeUse) : TradeRows :=
  let v := agencyProperty x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let a := x.agency

  [[pay v.authorityLiable a.taxPossessionCents, traceIf v.authorityLiable (v.authorityName.getD "")],
   [pay v.authorityLiable v.authorityShortfallCents]]

def civicAsset201_6Rows (x : PublicAndCollegeUse) : TradeRows :=
  let v := agencyProperty x
  let ok (b : Bool) := traceIf b "Applicable"
  let a := x.agency

  [[ok v.portOwned],
   [ok (a.owner == .venturaPort && !v.portOwned)],
   [ok (a.owner == .venturaPort && a.profitOrConcessionaire)],
   [ok (a.owner == .venturaPort && !a.withinBoundaries)]]

def civicAsset202_2Rows (x : PublicAndCollegeUse) : TradeRows :=
  let v := agencyProperty x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay v.institutionalLease v.reduceRentCents, pay v.institutionalLease v.refundRentCents],
   [pay v.institutionalLease v.directTaxRefundCents],
   [traceIf v.institutionalLease "No sale price or gross receipts adjustment"]]

def civicAsset202_5Rows (x : PublicAndCollegeUse) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.division8PersonaltyCollegeOrAuthorizedAuxiliary],
   [traceIf x.division8PersonaltyCollegeOrAuthorizedAuxiliary "Declaratory public school use"]]

def agencyAssessmentCalcRule (k : String) (x : PublicAndCollegeUse) : Option (Resolution InstitutionalAssessment) := do
  guard (["CA:202@RTC202.20177173","CA:203@RTC203.19985621","CA:201.1@RTC201.1.19814141","CA:201.2@RTC201.2.19916461","CA:201.3@RTC201.3.198714121","CA:201.4@RTC201.4.19895391","CA:201.5@RTC201.5.202571018","CA:201.6@RTC201.6.1996108716","CA:202.2@RTC202.2.1980676283","CA:202.5@RTC202.5.198126111.2"].contains k)
  let r ← applyAgencyProperty x
  return .onlyWhen true r r

theorem agencyAssessmentCalc_exact (k : String) (x : PublicAndCollegeUse) (r : InstitutionalAssessment) :
    resolve (agencyAssessmentCalcRule k) x = some r ↔ permits (agencyAssessmentCalcRule k) x r :=
  prescribed_effect _ _ _

inductive AgencyAssessmentQuestion where
  | civicAsset202 (facts : PublicAndCollegeUse)
  | civicAsset203 (facts : PublicAndCollegeUse)
  | civicAsset201_1 (facts : PublicAndCollegeUse)
  | civicAsset201_2 (facts : PublicAndCollegeUse)
  | civicAsset201_3 (facts : PublicAndCollegeUse)
  | civicAsset201_4 (facts : PublicAndCollegeUse)
  | civicAsset201_5 (facts : PublicAndCollegeUse)
  | civicAsset201_6 (facts : PublicAndCollegeUse)
  | civicAsset202_2 (facts : PublicAndCollegeUse)
  | civicAsset202_5 (facts : PublicAndCollegeUse)
  deriving Repr, ToJson, FromJson

def agencyAssessmentPlan : AgencyAssessmentQuestion → Plan TradeEffect
  | .civicAsset202 x => ⟨"CA:202@RTC202.20177173",civicAsset202Rows x⟩
  | .civicAsset203 x => ⟨"CA:203@RTC203.19985621",civicAsset203Rows x⟩
  | .civicAsset201_1 x => ⟨"CA:201.1@RTC201.1.19814141",civicAsset201_1Rows x⟩
  | .civicAsset201_2 x => ⟨"CA:201.2@RTC201.2.19916461",civicAsset201_2Rows x⟩
  | .civicAsset201_3 x => ⟨"CA:201.3@RTC201.3.198714121",civicAsset201_3Rows x⟩
  | .civicAsset201_4 x => ⟨"CA:201.4@RTC201.4.19895391",civicAsset201_4Rows x⟩
  | .civicAsset201_5 x => ⟨"CA:201.5@RTC201.5.202571018",civicAsset201_5Rows x⟩
  | .civicAsset201_6 x => ⟨"CA:201.6@RTC201.6.1996108716",civicAsset201_6Rows x⟩
  | .civicAsset202_2 x => ⟨"CA:202.2@RTC202.2.1980676283",civicAsset202_2Rows x⟩
  | .civicAsset202_5 x => ⟨"CA:202.5@RTC202.5.198126111.2",civicAsset202_5Rows x⟩

abbrev agencyAssessmentRule := readPlan agencyAssessmentPlan
theorem agencyAssessment_cases (k : String) (x : AgencyAssessmentQuestion) (v : Judgments TradeEffect) :
    resolve (agencyAssessmentRule k) x = some v ↔ permits (agencyAssessmentRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
