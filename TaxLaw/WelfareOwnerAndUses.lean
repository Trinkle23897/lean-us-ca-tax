import TaxLaw.MarketEntries
import TaxLaw.CommittedHousing
import TaxLaw.NonprofitUse
import TaxLaw.UseApportionment
import TaxLaw.CivicAndReligiousExemptions

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
/- AB 1485 and its first covered lien date https://www.boe.ca.gov/proptaxes/pdf/lta26032.pdf -/
inductive TribalOwnerKind where
  | outside | recognized | whollyOwned | charteredNonprofit
  deriving Repr, DecidableEq, ToJson, FromJson

structure NatureReserve where
  preservationMainPurpose : Bool := false
  exclusiveNaturalAreaOrRecreationalOpenSpace : Bool := false
  tribalKnowledgeOnly : Bool := false
  openToPublicReasonably : Bool := false
  independentOfAdjacentOwner : Bool := false
  reservedForDevelopment : Bool := false
  preservationObjective : Bool := false
  planGoalsAndActions : Bool := false
  resourcesAndRecreation : Bool := false
  includesTribalKnowledge : Bool := false
  threats : Bool := false
  timeline : Bool := false
  revenueOrLeaseOtherUse : Bool := false
  activityAdvancesPlan : Bool := false
  leaseAdvancesPlan : Bool := false
  generatesUBI : Bool := false
  subsidiaryUnderInitialAB1485 : Bool := false
  specifiedAcres : Nat := 0
  owner : TribalOwnerKind := .outside
  deriving Repr, ToJson, FromJson

def managementPlan (x : NatureReserve) :=
  x.preservationObjective && x.planGoalsAndActions && x.resourcesAndRecreation &&
  (x.owner == .outside || x.includesTribalKnowledge) && x.threats && x.timeline

def permittedRevenue (x : NatureReserve) :=
  managementPlan x && !x.generatesUBI && (x.activityAdvancesPlan || x.leaseAdvancesPlan)

structure ClearanceEvidence where
  veterans : Bool := false
  organization501c3Or23701d : Bool := false
  veterans501c4Or19OrStateFOrW : Bool := false
  qualifiedLLCMembers : Bool := false
  ownIRSOrFTBLetter : Bool := false
  allNonprofitMemberLetters : Bool := false
  statutoryExceptionSeparatelyVerified : Bool := false
  validFiledCertificate : Bool := false
  dedicationDeficiency : Bool := false
  certifiedConformingAmendment : Bool := false
  certificationFiled : Option California.Date := none
  deriving Repr, ToJson, FromJson

def clearanceForUse (c : ClearanceEvidence) :=
  if c.statutoryExceptionSeparatelyVerified then c.validFiledCertificate
  else (WelfareLand.station (c.veterans,c.organization501c3Or23701d,
    c.veterans501c4Or19OrStateFOrW,c.qualifiedLLCMembers && (c.ownIRSOrFTBLetter || c.allNonprofitMemberLetters),
    false,c.validFiledCertificate)).getD false

structure LeaseToPublicInstitution where
  income : Nat := 0
  maintenanceAndOperation : Nat := 0
  governmentWouldQualifyIfByOwner : Bool := false
  publicEducation : Bool := false
  politicalSubdivision : Bool := false
  withinBoundaries : Bool := false
  jointUse : Bool := false
  churchClaimedReligious : Bool := false
  annualWelfareLeaseCopy : Bool := false
  annualChurchAffirmations : Bool := false
  deriving Repr, ToJson, FromJson

structure CoveredClinic where
  previousCharitable : Nat := 0
  previousAll : Nat := 0
  currentCharitable : Nat := 0
  currentAll : Nat := 0
  psychiatricCareChildren : Bool := false
  nonprofitMultispecialty : Bool := false
  physicianGeneralPracticeLease : Bool := false
  deriving Repr, ToJson, FromJson

def clinicHospital (z : CoveredClinic) :=
  !z.physicianGeneralPracticeLease && (z.psychiatricCareChildren ||
    (z.nonprofitMultispecialty && z.previousAll > 0 && z.currentAll > 0 &&
     z.previousCharitable ≤ z.previousAll && z.currentCharitable ≤ z.currentAll &&
     z.previousCharitable*z.currentAll ≤ z.currentCharitable*z.previousAll))

structure WorkOnExemptSite where
  religiousHospitalOrCharitableOnly : Bool := false
  razedToReplace : Bool := false
  physicalOnsiteVisible : Bool := false
  finished : Bool := false
  abandonmentClaim : Bool := false
  delayBeyondControlReasonableOrdinaryCareNoNeglect : Bool := false
  deriving Repr, ToJson, FromJson

def exemptConstruction (w : WorkOnExemptSite) :=
  w.religiousHospitalOrCharitableOnly && (w.razedToReplace || w.physicalOnsiteVisible) &&
    !w.finished && (!w.abandonmentClaim || w.delayBeyondControlReasonableOrdinaryCareNoNeglect)

structure NonprofitAssetFacts where
  fiscal : Nat := 2025
  decision : California.Date := ⟨2025,1,1⟩
  exclusiveMuseum : Bool := false
  primaryOrNecessaryIncidentalMuseum : Bool := false
  annualRummageStorageGivingNetToCityCountyMuseum : Bool := false
  mixedOrBelowCollegeOnlyEligibleSchool : Bool := false
  initialDefectFound : Bool := false
  initialFiling : Option California.Date := none
  entity : Option WelfareLand.Nonprofit := none
  mixed : Option WelfareLand.MixedUse := none
  preserve : Option NatureReserve := none
  clearance : Option ClearanceEvidence := none
  lease : Option LeaseToPublicInstitution := none
  clinic : Option CoveredClinic := none
  construction : Option WorkOnExemptSite := none
  deriving Repr, FromJson, ToJson

structure WelfareQualification where
  cureBy : Option California.Date
  amended : Bool
  clearance : Option Bool
  dedicated : Bool
  clinicHospital : Option Bool
  qualified : Bool
  mixed : Option WelfareLand.Estimate
  fileActivityProof : Bool
  management : Bool
  disregardConservationRevenue : Bool
  reserveYear : Bool
  naturalReserve : Bool
  tribal : Option Bool
  construction : Bool
  school : Bool
  museum : Bool
  publicLease : Bool
  jointLeaseCopy : Bool
  useChurchClaim : Bool
  deriving Repr, DecidableEq, ToJson

def assessNonprofitUse (x : NonprofitAssetFacts) : WelfareQualification :=
  let initial := x.initialFiling.filter (·.valid)
  let cure := (initial.filter fun _ => x.initialDefectFound && x.clearance.any (·.dedicationDeficiency)).map
    fun d => California.Date.mk (d.year+1) 1 1
  let amended := x.clearance.any fun z => z.certifiedConformingAmendment &&
    z.certificationFiled.any (fun d => d.valid && initial.any (·.stamp ≤ d.stamp) &&
      d.stamp ≤ x.decision.stamp && cure.any (·.stamp ≥ d.stamp))
  let letter := x.clearance.map clearanceForUse
  let hospital := x.clinic.map clinicHospital
  let original := x.entity.orElse (fun _ => x.mixed.map (·.ordinaryEntitlement))
  let org := original.map fun o => {o with
    exemptionDeterminationAndFiledClearance := letter.getD o.exemptionDeterminationAndFiledClearance
    irrevocableDocuments := amended || (o.irrevocableDocuments && !x.initialDefectFound)
    hospital := hospital.getD o.hospital}
  let qualified := org.any WelfareLand.primary
  let mixed := x.mixed.bind fun m => org.bind fun o =>
    (WelfareLand.assess {m with ordinaryEntitlement := o}).toOption
  let permit := x.preserve.any permittedRevenue
  let natural := x.decision.valid && x.fiscal ≥ 1983 &&
    x.fiscal ≤ (if x.decision.stamp ≥ 20260929 then 2032 else 2027)
  let park := x.preserve.filter fun z => z.openToPublicReasonably &&
    (!z.revenueOrLeaseOtherUse || permit)
  let exempt := park.any fun z => natural && z.owner == .outside &&
    WelfareLand.preservation false x.fiscal
      (qualified && z.preservationMainPurpose && z.exclusiveNaturalAreaOrRecreationalOpenSpace)
      z.reservedForDevelopment z.specifiedAcres z.independentOfAdjacentOwner
  let before := x.decision.stamp < 20260927
  let tribal := x.preserve.bind fun z =>
    if !x.decision.valid then none
    else if x.decision.stamp < 20260210 || x.fiscal < 2026 || x.fiscal > 2031 then some false
    else
      let owner := if before then z.owner == .recognized || z.subsidiaryUnderInitialAB1485
        else z.owner != .outside
      some (WelfareLand.preservation true x.fiscal
        (owner && park.isSome && (z.exclusiveNaturalAreaOrRecreationalOpenSpace || z.tribalKnowledgeOnly))
        z.reservedForDevelopment z.specifiedAcres z.independentOfAdjacentOwner)
  let leaseTest := x.lease.filter fun q => (q.publicEducation || q.governmentWouldQualifyIfByOwner) &&
    (!q.politicalSubdivision || q.withinBoundaries) && q.income ≤ q.maintenanceAndOperation
  let joint := leaseTest.filter fun q => q.publicEducation && q.jointUse
  let church := joint.any (fun q => q.churchClaimedReligious && q.annualChurchAffirmations)
  let museum := (x.exclusiveMuseum && x.primaryOrNecessaryIncidentalMuseum) || x.annualRummageStorageGivingNetToCityCountyMuseum
  { cureBy := cure
    amended := amended
    clearance := letter
    dedicated := org.any (·.irrevocableDocuments)
    clinicHospital := hospital
    qualified := qualified
    mixed := mixed
    fileActivityProof := x.mixed.any (·.useIncomeSubjectToFederalUBIT)
    management := x.preserve.any managementPlan
    disregardConservationRevenue := permit
    reserveYear := natural
    naturalReserve := exempt
    tribal := tribal
    construction := x.construction.any exemptConstruction
    school := qualified && x.mixedOrBelowCollegeOnlyEligibleSchool
    museum := museum && qualified
    publicLease := (qualified && leaseTest.isSome) || church
    jointLeaseCopy := qualified && joint.any (·.annualWelfareLeaseCopy)
    useChurchClaim := church }

def applyAssessNonprofitUse (x : NonprofitAssetFacts) := some (assessNonprofitUse x)
def reserveBoundary (acres : Nat) : NonprofitAssetFacts :=
  {entity := some nonprofitCenter, preserve := some {
     preservationMainPurpose := true, exclusiveNaturalAreaOrRecreationalOpenSpace := true,
     openToPublicReasonably := true, specifiedAcres := acres}}

def tribalReserve (year : Nat) : NonprofitAssetFacts :=
  {fiscal := year, decision := ⟨2026,9,27⟩, preserve := some {
     owner := .charteredNonprofit, tribalKnowledgeOnly := true, openToPublicReasonably := true}}

def clinicCare (subsidized : Nat) : NonprofitAssetFacts :=
  {clinic := some ⟨50,100,subsidized,200,false,true,false⟩, entity := some WelfareLand.hospitalExample}

theorem reserve_acres_and_tribal_start :
    (assessNonprofitUse (reserveBoundary 29999)).naturalReserve = true ∧
    (assessNonprofitUse (reserveBoundary 30000)).naturalReserve = false ∧
    (assessNonprofitUse (tribalReserve 2025)).tribal = some false ∧
    (assessNonprofitUse (tribalReserve 2026)).tribal = some true := by decide +kernel

theorem subsidized_care_must_keep_share :
    (assessNonprofitUse (clinicCare 99)).qualified = false ∧
    (assessNonprofitUse (clinicCare 100)).qualified = true := by decide +kernel

theorem unallocated_three_quarters :
    (assessNonprofitUse {mixed := some (WelfareLand.occupiedPart 7500)}).mixed.map (·.measure) = some .exemptTime ∧
    (assessNonprofitUse {mixed := some (WelfareLand.occupiedPart 7501)}).mixed.map (·.measure) = some .stateIncome := by decide +kernel
def recognizedReserve (d : Nat) : NonprofitAssetFacts :=
  {fiscal := 2026, decision := ⟨2026,2,d⟩, preserve := some {
    owner := .recognized, openToPublicReasonably := true, tribalKnowledgeOnly := true}}

theorem state_recognizes_prior_lien_on_enactment :
    (assessNonprofitUse (recognizedReserve 9)).tribal = some false ∧
    (assessNonprofitUse (recognizedReserve 10)).tribal = some true := by decide +kernel

def exemptUse214_01Rows (x : NonprofitAssetFacts) : TradeRows :=
  let v := assessNonprofitUse x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[ok v.dedicated],
   [day v.cureBy, ok v.amended],
   [ok (x.fiscal ≥ 2005)]]

def exemptUse214_02Rows (x : NonprofitAssetFacts) : TradeRows :=
  let v := assessNonprofitUse x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.naturalReserve],
   [ok (x.preserve.any (fun z => z.specifiedAcres < 30000 || z.independentOfAdjacentOwner))],
   [ok (x.preserve.any (fun z => z.reservedForDevelopment))],
   [ok v.disregardConservationRevenue],
   [ok (x.preserve.any (fun z => v.disregardConservationRevenue && z.activityAdvancesPlan))],
   [ok (x.preserve.any (fun z => v.disregardConservationRevenue && z.leaseAdvancesPlan))],
   [ok (x.preserve.any (fun z => !z.generatesUBI))],
   [ok v.management],
   [ok (x.preserve.any (fun z => z.preservationObjective && z.planGoalsAndActions))],
   [ok (x.preserve.any (fun z => z.preservationObjective))],
   [ok (x.preserve.any (fun z => z.planGoalsAndActions))],
   [ok (x.preserve.any (fun z => z.resourcesAndRecreation && z.threats))],
   [ok (x.preserve.any (fun z => z.resourcesAndRecreation))],
   [ok (x.preserve.any (fun z => z.threats))],
   [ok (x.preserve.any (fun z => z.timeline))],
   [ok v.reserveYear],
   [ok (x.fiscal ≥ 2005)],
   [ok (x.fiscal ≥ 2013)]]

def exemptUse214_03Rows (x : NonprofitAssetFacts) : TradeRows :=
  let v := assessNonprofitUse x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.tribal.any (fun z => z))],
   [ok (x.preserve.any (fun z => z.reservedForDevelopment))],
   [ok v.disregardConservationRevenue],
   [ok (x.preserve.any (fun z => v.disregardConservationRevenue && z.activityAdvancesPlan))],
   [ok (x.preserve.any (fun z => v.disregardConservationRevenue && z.leaseAdvancesPlan))],
   [ok (x.preserve.any (fun z => !z.generatesUBI))],
   [ok v.management],
   [ok (x.preserve.any (fun z => z.preservationObjective && z.planGoalsAndActions))],
   [ok (x.preserve.any (fun z => z.preservationObjective))],
   [ok (x.preserve.any (fun z => z.planGoalsAndActions))],
   [ok (x.preserve.any (fun z => z.resourcesAndRecreation && z.threats))],
   [ok (x.preserve.any (fun z => z.resourcesAndRecreation && z.includesTribalKnowledge))],
   [ok (x.preserve.any (fun z => z.threats))],
   [ok (x.preserve.any (fun z => z.timeline))],
   [ok (x.fiscal ≥ 2026 && x.fiscal ≤ 2031)],
   [ok (x.decision.stamp ≥ 20260927 && x.decision.year < 2033)]]

def exemptUse214_05Rows (x : NonprofitAssetFacts) : TradeRows :=
  let v := assessNonprofitUse x
  let ok (b : Bool) := traceIf b "Applicable"
  let measure (b : WelfareLand.Basis) := fractionProjection (v.mixed.filter (·.measure == b)) (fun z => (z.taxableValueNumerator,z.taxableValueDenominator))
  let proofs (s : String) := traceIf v.fileActivityProof s

  [[ok v.mixed.isSome],
   [measure .all],
   [measure .exemptIncome],
   [measure .exemptTime],
   [ok (x.mixed.any (fun z => z.reasonablyIdentifiedPartDollars.isNone))],
   [measure .stateIncome],
   [ok v.fileActivityProof],
   [proofs "Preceding IRS returns"],
   [proofs "Activity time and attribution"],
   [proofs "List unrelated activities"],
   [traceIf (v.mixed.any (·.measure == .stateIncome)) "Provide all and exempt California income"],
   [proofs "Provide other BOE requirements"],
   [ok v.qualified]]

def exemptUse214_14Rows (x : NonprofitAssetFacts) : TradeRows :=
  let v := assessNonprofitUse x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.museum],
   [ok x.exclusiveMuseum],
   [ok x.primaryOrNecessaryIncidentalMuseum],
   [traceIf v.museum "Indispensability unnecessary"],
   [ok (x.exclusiveMuseum && !x.primaryOrNecessaryIncidentalMuseum && !x.annualRummageStorageGivingNetToCityCountyMuseum)],
   [ok x.annualRummageStorageGivingNetToCityCountyMuseum],
   [ok (x.fiscal ≥ 2005)]]

def exemptUse214_2Rows (x : NonprofitAssetFacts) : TradeRows :=
  let v := assessNonprofitUse x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.construction.any (fun z => v.construction && z.razedToReplace))],
   [ok (x.construction.any (fun z => v.construction && z.physicalOnsiteVisible))]]

def exemptUse214_5Rows (x : NonprofitAssetFacts) : TradeRows :=
  let v := assessNonprofitUse x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.school],
   [ok (x.fiscal ≥ 2005)]]

def exemptUse214_6Rows (x : NonprofitAssetFacts) : TradeRows :=
  let v := assessNonprofitUse x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.publicLease],
   [ok (x.lease.any (fun z => z.income ≤ z.maintenanceAndOperation))],
   [ok (x.lease.any (fun z => !z.politicalSubdivision || z.withinBoundaries))],
   [ok v.jointLeaseCopy],
   [ok v.useChurchClaim],
   [ok (x.lease.any (fun z => z.income ≤ z.maintenanceAndOperation))],
   [ok (x.lease.any (fun z => !z.politicalSubdivision || z.withinBoundaries))]]

def exemptUse214_8Rows (x : NonprofitAssetFacts) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.clearance.any (fun z => !z.veterans && clearanceForUse z))],
   [ok (x.clearance.any (fun z => z.veterans && clearanceForUse z))],
   [ok (x.clearance.any (fun z => z.validFiledCertificate))],
   [ok (x.clearance.any (fun z => z.qualifiedLLCMembers))],
   [ok (x.clearance.any (fun z => z.qualifiedLLCMembers && !z.ownIRSOrFTBLetter && z.allNonprofitMemberLetters))],
   [ok (x.fiscal ≥ 2005)]]

def exemptUse214_9Rows (x : NonprofitAssetFacts) : TradeRows :=
  let v := assessNonprofitUse x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.clinicHospital.any (fun z => z))],
   [ok (x.clinic.any (fun z => z.physicianGeneralPracticeLease))]]

def welfareAssetsCalcRule (k : String) (x : NonprofitAssetFacts) : Option (Resolution WelfareQualification) := do
  guard (["CA:214.01@RTC214.01.20043543","CA:214.02@RTC214.02.20268141","CA:214.03@RTC214.03.20265841","CA:214.05@RTC214.05.198816063","CA:214.14@RTC214.14.20043547","CA:214.2@RTC214.2.199211805","CA:214.5@RTC214.5.20043545","CA:214.6@RTC214.6.2009675","CA:214.8@RTC214.8.20062242","CA:214.9@RTC214.9.198712282"].contains k)
  let r ← applyAssessNonprofitUse x
  return .onlyWhen true r r

theorem welfareAssetsCalc_exact (k : String) (x : NonprofitAssetFacts) (r : WelfareQualification) :
    resolve (welfareAssetsCalcRule k) x = some r ↔ permits (welfareAssetsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive WelfareAssetsQuestion where
  | exemptUse214_01 (facts : NonprofitAssetFacts)
  | exemptUse214_02 (facts : NonprofitAssetFacts)
  | exemptUse214_03 (facts : NonprofitAssetFacts)
  | exemptUse214_05 (facts : NonprofitAssetFacts)
  | exemptUse214_14 (facts : NonprofitAssetFacts)
  | exemptUse214_2 (facts : NonprofitAssetFacts)
  | exemptUse214_5 (facts : NonprofitAssetFacts)
  | exemptUse214_6 (facts : NonprofitAssetFacts)
  | exemptUse214_8 (facts : NonprofitAssetFacts)
  | exemptUse214_9 (facts : NonprofitAssetFacts)
  deriving Repr, ToJson, FromJson

def welfareAssetsPlan : WelfareAssetsQuestion → Plan TradeEffect
  | .exemptUse214_01 x => ⟨"CA:214.01@RTC214.01.20043543",exemptUse214_01Rows x⟩
  | .exemptUse214_02 x => ⟨"CA:214.02@RTC214.02.20268141",exemptUse214_02Rows x⟩
  | .exemptUse214_03 x => ⟨"CA:214.03@RTC214.03.20265841",exemptUse214_03Rows x⟩
  | .exemptUse214_05 x => ⟨"CA:214.05@RTC214.05.198816063",exemptUse214_05Rows x⟩
  | .exemptUse214_14 x => ⟨"CA:214.14@RTC214.14.20043547",exemptUse214_14Rows x⟩
  | .exemptUse214_2 x => ⟨"CA:214.2@RTC214.2.199211805",exemptUse214_2Rows x⟩
  | .exemptUse214_5 x => ⟨"CA:214.5@RTC214.5.20043545",exemptUse214_5Rows x⟩
  | .exemptUse214_6 x => ⟨"CA:214.6@RTC214.6.2009675",exemptUse214_6Rows x⟩
  | .exemptUse214_8 x => ⟨"CA:214.8@RTC214.8.20062242",exemptUse214_8Rows x⟩
  | .exemptUse214_9 x => ⟨"CA:214.9@RTC214.9.198712282",exemptUse214_9Rows x⟩

abbrev welfareAssetsRule := readPlan welfareAssetsPlan
theorem welfareAssets_cases (k : String) (x : WelfareAssetsQuestion) (v : Judgments TradeEffect) :
    resolve (welfareAssetsRule k) x = some v ↔ permits (welfareAssetsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
