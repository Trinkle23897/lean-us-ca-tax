import TaxLaw.MarketEntries
import TaxLaw.OwnerAndVeteranAssessment
import TaxLaw.CountyAppealEvidence
import TaxLaw.CountyRecordsAndAuthority
import TaxLaw.DisasterRollsInOriginalYears
import TaxLaw.LocalValuationChallenge

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive PublicFacilityUse where
  | fairground | convention | performance | exhibition | other
  deriving Repr, DecidableEq, ToJson, FromJson

def hearingForOwner (q : Parcel.AssessmentAppeal) (facts : Option HomeExemptionFacts) :=
  let home := facts.all fun g =>
    let r := ownerTaxBill g
    g.kind == .single && r.ownerPresent && r.ordinaryExemptionCents == 0 &&
      (!g.vet.isSome || r.disability.any (·.exemptCents == 0)) &&
      !g.home.any (·.anyOwnerVeteranExemption)
  if q.hearing == .principalSingleFamilyQualifying && !home then {q with hearing := .other} else q

def countyCertificateCode : Parcel.OfficialCopy → Nat
  | .redemptionCertificate => 1
  | .installmentRedemption => 2
  | .assessedEntry => 3
  | .photograph _ => 4

def challenge177 (q : RealEstateLaw.Objection) : Option RealEstateLaw.Reviewable := do
  let v ← RealEstateLaw.baseAppeal "177" q
  return v.result

structure CountyProceedingFacts where
  year : Nat := 2025
  facility : PublicFacilityUse := .fairground
  agency : Parcel.TaxOffice := .city
  keeper : Parcel.TaxOffice := .county
  collectorSignature : Bool := false
  filedWithSecretary : Bool := false
  sworn : Bool := false
  publicRecordFeeBarred : Bool := false
  boardApprovedCertificateCost : Bool := false
  titleProceeding : Bool := false
  revenueFromListedLien : Bool := false
  lienSatisfied : Bool := false
  separateAgencies : Bool := false
  jointApportionment : Bool := false
  certificateCostCents : Nat := 0
  lienAtCreationCents : Nat := 0
  satisfiedPaymentCents : Nat := 0
  balanceCents : Nat := 0
  satisfactionDay : Option California.Date := none
  minimal : Option Parcel.Minimal := none
  appeal : Option Parcel.AssessmentAppeal := none
  home : Option HomeExemptionFacts := none
  electronic : Option Parcel.BOEForm := none
  copy : Option Parcel.OfficialCopy := none
  deed : Option RealEstateLaw.Objection := none
  flood : Option Weather.Resident := none
  deriving Repr, FromJson, ToJson

structure CountyAdministrativeResult where
  limit : Option Nat
  exemptible : Option Bool
  copyChargeCents : Option Nat
  certificateCents : Option Nat
  lienFields : Option RealEstateLaw.RecordEffect
  substituteAgency : Bool
  auditOfficer : Option String
  proof : Option Parcel.EvidenceReport
  homeAtIssue : Bool
  facsimileValid : Bool
  acceptDigital : Bool
  optionalFeeCents : Option Nat
  deedLimit : Option California.Date
  deedTimely : Option Bool
  fiveYears : Bool
  floodRelief : Option Weather.Postpone
  deriving Repr, DecidableEq, ToJson

def processCountyFiling (x : CountyProceedingFacts) : CountyAdministrativeResult :=
  let low := (x.minimal.filter fun p => p.lienDate.valid && p.lienDate.year ≥ 2020 &&
    p.countyAdoptedAndStillEffective.all California.Date.valid).map fun p =>
      {p with temporaryAndTransitoryListedPublicVenue := p.temporaryAndTransitoryListedPublicVenue && x.facility != .other}
  let petition := x.appeal.map fun z => hearingForOwner z x.home
  let record := fun k q => (RealEstateLaw.recording k q).map (·.result)
  let digital := x.electronic.filter (fun t => x.year ≥ 2025 && RealEstateLaw.eSign t)
  let deed := x.deed.bind challenge177
  let claim := deed.bind fun z => match z with
    | .timelySuitOrDefenseNo351Through358 t d => some (t,d)
    | _ => none
  let early := x.deed.any fun z => match z with
    | .byAgency true bought issued _ _ _ => bought.any (fun d => issued.stamp ≤ (Procedure.months d 60).stamp)
    | _ => false
  let relief := (x.flood.filter fun z => z.event == .feb1986).bind fun z => (Weather.original z).toOption
  { limit := low.map Parcel.stateMaximum
    exemptible := low.map Parcel.low
    copyChargeCents := (x.copy.filter fun _ => !x.publicRecordFeeBarred).map RealEstateLaw.copyCharge
    certificateCents := if x.boardApprovedCertificateCost then some x.certificateCostCents else none
    lienFields := record "163" (.lienProceeds x.revenueFromListedLien x.lienSatisfied)
    substituteAgency := record "163.5" (.title x.titleProceeding x.agency "") == some .agencyGoverningBodyCounselAndComparableLocalProvisions
    auditOfficer := (record "164" (.audit x.agency x.keeper x.separateAgencies x.jointApportionment)).bind fun z => match z with | .mayAuditAndAgreeToAcceptOneReport officer => some officer | _ => none
    proof := petition.bind fun a => (Parcel.argue a).toOption
    homeAtIssue := petition.any (·.hearing == .principalSingleFamilyQualifying)
    facsimileValid := x.collectorSignature && x.filedWithSecretary && x.sworn
    acceptDigital := digital.isSome
    optionalFeeCents := digital.map (·.reasonableAcceptanceCost)
    deedLimit := claim.map Prod.snd
    deedTimely := claim.map Prod.fst
    fiveYears := early && deed.isSome
    floodRelief := relief }

def applyProcessCountyFiling (x : CountyProceedingFacts) := some (processCountyFiling x)
def countyPetition (postmarkDay : Nat) : CountyProceedingFacts :=
  {appeal := some (Parcel.envelope postmarkDay .principalSingleFamilyQualifying), home := some assessedOwner,
   electronic := some ⟨true,true,true,true,500⟩, collectorSignature := true, filedWithSecretary := true,
   sworn := true, copy := some (.photograph 175), boardApprovedCertificateCost := true,
   certificateCostCents := 940, titleProceeding := true, jointApportionment := true, separateAgencies := true}

def lowCostProperty (y : Nat) (temporary building : Bool) : CountyProceedingFacts :=
  {minimal := some ⟨⟨y,1,1⟩,some ⟨2025,1,1⟩,50000,false,true,12000,true,temporary,building⟩}

def claimFlood (damage : Nat) : CountyProceedingFacts :=
  match RealEstateLaw.flood86 damage with
  | .claim q => {flood := some q, year := 1986}
  | _ => {}

theorem transition_and_building :
    (processCountyFiling (lowCostProperty 2029 false false)).exemptible = some true ∧
    (processCountyFiling (lowCostProperty 2030 false false)).exemptible = some false ∧
    (processCountyFiling (lowCostProperty 2030 true true)).exemptible = some false := by decide +kernel

theorem postal_and_appeal :
    (processCountyFiling (countyPetition 15)).proof.map (·.filingInTimeByMailRule) = some true ∧
    (processCountyFiling (countyPetition 16)).proof.map (·.filingInTimeByMailRule) = some false ∧
    (processCountyFiling (countyPetition 15)).proof.map (·.rebuttableTaxpayerPresumptionAtHearing) = some true ∧
    (processCountyFiling {deed := some (RealEstateLaw.earlyDeed true)}).deedTimely = some false := by decide +kernel

theorem historic_flood_threshold :
    (processCountyFiling (claimFlood 9999)).floodRelief.map (·.deferred) = some false ∧
    (processCountyFiling (claimFlood 10000)).floodRelief.bind (·.correctedDue) = some ⟨1986,6,14⟩ := by decide +kernel
def countyRecords162Rows (x : CountyProceedingFacts) : TradeRows :=
  let v := processCountyFiling x
  let copy (n : Nat) := centProjection (v.copyChargeCents.filter fun _ => x.copy.any (fun z => countyCertificateCode z == n)) id

  [[centProjection v.copyChargeCents (fun z => z)],
   [copy 1],
   [copy 2],
   [copy 3],
   [copy 4, traceIf v.copyChargeCents.isSome "County general fund"]]

def countyRecords163Rows (x : CountyProceedingFacts) : TradeRows :=
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let lien := x.revenueFromListedLien
  let satisfied := lien && x.lienSatisfied

  [[traceIf lien "Annual parcel notices to assessor"],
   [pay lien x.lienAtCreationCents],
   [pay satisfied x.satisfiedPaymentCents, day (x.satisfactionDay.filter fun _ => satisfied), traceIf satisfied "Identify payor"],
   [pay lien x.balanceCents]]

def countyRecords164Rows (x : CountyProceedingFacts) : TradeRows :=
  let v := processCountyFiling x

  [[traceIf v.auditOfficer.isSome "May audit and agree to a shared report"],
   [traceIf v.auditOfficer.isSome (v.auditOfficer.getD "")]]

def countyRecords166Rows (x : CountyProceedingFacts) : TradeRows :=
  let v := processCountyFiling x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.proof.any (fun z => z.filingInTimeByMailRule))],
   [ok (x.appeal.any (fun z => z.mailing.explicitSection166Override))],
   [ok (x.appeal.any (fun z => z.mailing.propertyFilingForSpecifiedTimeAndDate))],
   [ok (v.proof.any (fun z => z.statementOrAffidavitTooLate))],
   [traceIf x.appeal.isSome "Construction favorable to taxpayer"]]

def countyRecords167Rows (x : CountyProceedingFacts) : TradeRows :=
  let v := processCountyFiling x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.proof.any (fun z => z.rebuttableTaxpayerPresumptionAtHearing))],
   [ok (x.appeal.any (fun z => z.hearing == .escapeOmittedOwnership || z.hearing == .escapeOmittedBusiness || z.hearing == .escapeNoBuildingPermit))],
   [ok v.homeAtIssue],
   [ok (x.home.any (fun z => z.kind == .single && (ownerTaxBill z).ownerPresent))],
   [ok v.homeAtIssue]]

def countyRecords168Rows (x : CountyProceedingFacts) : TradeRows :=
  let v := processCountyFiling x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.facsimileValid],
   [traceIf v.facsimileValid "Equal legal effect"]]

def countyRecords177Rows (x : CountyProceedingFacts) : TradeRows :=
  let v := processCountyFiling x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day v.deedLimit],
   [ok (v.deedTimely.any (fun z => z))],
   [traceIf v.deedLimit.isSome "CCP §§351–358 excluded"],
   [day v.deedLimit],
   [ok v.fiveYears]]

def countyRecords181Rows (x : CountyProceedingFacts) : TradeRows :=
  let v := processCountyFiling x
  let ok (b : Bool) := traceIf b "Applicable"
  let flood := x.flood.any fun z => z.event == .feb1986 && z.governorAnd170OrdinanceForEvent

  List.flatten
    [[[ok v.floodRelief.isSome]],
     List.replicate 3 [ok flood],
     [[ok (v.floodRelief.any (fun z => z.chapterProperty))],
      [ok (x.flood.any (fun z => z.timely170 && z.assessorReceivedClaim.stamp ≤ 19860410))]]]

def countyRecords185Rows (x : CountyProceedingFacts) : TradeRows :=
  let v := processCountyFiling x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[ok (v.floodRelief.any (·.deferred)), day (v.floodRelief.bind (·.correctedDue))],
   [ok (v.floodRelief.any (fun z => z.penaltyBadFaith))],
   [ok (x.flood.any (fun z => z.impounded))]]

def countyRecords155_20Rows (x : CountyProceedingFacts) : TradeRows :=
  let v := processCountyFiling x
  let ok (b : Bool) := traceIf b "Applicable"
  let venue (k : PublicFacilityUse) := ok (x.facility == k && v.limit == some 50000 && x.minimal.any (·.lienDate.year ≥ 2030))

  [[ok (v.exemptible.any (fun z => z))],
   [cashProjection v.limit (fun z => z)],
   [ok (v.limit == some 50000)],
   [ok (x.minimal.any (fun z => v.limit == some 50000 && z.lienDate.year < 2030))],
   [ok (x.minimal.any (fun z => v.limit == some 50000 && z.lienDate.year ≥ 2030))],
   [venue .convention],
   [venue .performance],
   [venue .exhibition],
   [ok (x.minimal.any (fun z => z.costsExceedAllProceeds))],
   [traceIf (v.exemptible == some true) "Assessor may omit enrollment or enroll and exempt"],
   [ok (x.minimal.any (fun z => z.on52List))],
   [ok (x.minimal.any (fun z => z.countyAdoptedAndStillEffective.any (·.stamp ≤ z.lienDate.stamp)))],
   [ok (x.minimal.any (fun z => z.newConstructionIncluded && z.adjustedBaseOrPersonalFull ≤ 10000))]]

def countyRecords162_1Rows (x : CountyProceedingFacts) : TradeRows :=
  let v := processCountyFiling x
  let ok (b : Bool) := traceIf b "Applicable"

  [[centProjection v.certificateCents (fun z => z)],
   [ok x.boardApprovedCertificateCost]]

def countyRecords163_5Rows (x : CountyProceedingFacts) : TradeRows :=
  let v := processCountyFiling x
  let ok (b : Bool) := traceIf b "Applicable"
  let agency := v.substituteAgency

  [[ok agency],
   [traceIf agency "Agency"],
   [traceIf agency "Governing body"],
   [traceIf agency "Legal counsel"],
   [traceIf agency "Apply comparable local provisions"]]

def countyRecords168_1Rows (x : CountyProceedingFacts) : TradeRows :=
  let v := processCountyFiling x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.acceptDigital],
   [ok (x.electronic.any (fun z => z.perjuryBlockCoversAll))],
   [ok (x.electronic.any (fun z => z.authenticationApproved))],
   [centProjection v.optionalFeeCents (fun z => z)],
   [traceIf (x.year ≥ 2025) "County adopts necessary procedures"],
   [ok v.acceptDigital],
   [ok (x.electronic.any (fun z => z.civil1633Signature))]]

def assessmentCalendarCalcRule (k : String) (x : CountyProceedingFacts) : Option (Resolution CountyAdministrativeResult) := do
  guard (["CA:162@RTC162.20112071","CA:163@RTC163.19955274","CA:164@RTC164.19571565","CA:166@RTC166.1970748","CA:167@RTC167.20112201","CA:168@RTC168.19824311","CA:177@RTC177.19531655","CA:181@RTC181.200277511","CA:185@RTC185.198611104","CA:155.20@RTC155.20.20244981","CA:162.1@RTC162.1.20112072","CA:163.5@RTC163.5.1957155","CA:168.1@RTC168.1.20242171"].contains k)
  let r ← applyProcessCountyFiling x
  return .onlyWhen true r r

theorem assessmentCalendarCalc_exact (k : String) (x : CountyProceedingFacts) (r : CountyAdministrativeResult) :
    resolve (assessmentCalendarCalcRule k) x = some r ↔ permits (assessmentCalendarCalcRule k) x r :=
  prescribed_effect _ _ _

inductive AssessmentCalendarQuestion where
  | countyRecords162 (facts : CountyProceedingFacts)
  | countyRecords163 (facts : CountyProceedingFacts)
  | countyRecords164 (facts : CountyProceedingFacts)
  | countyRecords166 (facts : CountyProceedingFacts)
  | countyRecords167 (facts : CountyProceedingFacts)
  | countyRecords168 (facts : CountyProceedingFacts)
  | countyRecords177 (facts : CountyProceedingFacts)
  | countyRecords181 (facts : CountyProceedingFacts)
  | countyRecords185 (facts : CountyProceedingFacts)
  | countyRecords155_20 (facts : CountyProceedingFacts)
  | countyRecords162_1 (facts : CountyProceedingFacts)
  | countyRecords163_5 (facts : CountyProceedingFacts)
  | countyRecords168_1 (facts : CountyProceedingFacts)
  deriving Repr, ToJson, FromJson

def assessmentCalendarPlan : AssessmentCalendarQuestion → Plan TradeEffect
  | .countyRecords162 x => ⟨"CA:162@RTC162.20112071",countyRecords162Rows x⟩
  | .countyRecords163 x => ⟨"CA:163@RTC163.19955274",countyRecords163Rows x⟩
  | .countyRecords164 x => ⟨"CA:164@RTC164.19571565",countyRecords164Rows x⟩
  | .countyRecords166 x => ⟨"CA:166@RTC166.1970748",countyRecords166Rows x⟩
  | .countyRecords167 x => ⟨"CA:167@RTC167.20112201",countyRecords167Rows x⟩
  | .countyRecords168 x => ⟨"CA:168@RTC168.19824311",countyRecords168Rows x⟩
  | .countyRecords177 x => ⟨"CA:177@RTC177.19531655",countyRecords177Rows x⟩
  | .countyRecords181 x => ⟨"CA:181@RTC181.200277511",countyRecords181Rows x⟩
  | .countyRecords185 x => ⟨"CA:185@RTC185.198611104",countyRecords185Rows x⟩
  | .countyRecords155_20 x => ⟨"CA:155.20@RTC155.20.20244981",countyRecords155_20Rows x⟩
  | .countyRecords162_1 x => ⟨"CA:162.1@RTC162.1.20112072",countyRecords162_1Rows x⟩
  | .countyRecords163_5 x => ⟨"CA:163.5@RTC163.5.1957155",countyRecords163_5Rows x⟩
  | .countyRecords168_1 x => ⟨"CA:168.1@RTC168.1.20242171",countyRecords168_1Rows x⟩

abbrev assessmentCalendarRule := readPlan assessmentCalendarPlan
theorem assessmentCalendar_cases (k : String) (x : AssessmentCalendarQuestion) (v : Judgments TradeEffect) :
    resolve (assessmentCalendarRule k) x = some v ↔ permits (assessmentCalendarRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
