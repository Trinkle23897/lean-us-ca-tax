import TaxLaw.ManufacturedHomeValues
import TaxLaw.ParcelPartition
import TaxLaw.AbstractRedemption

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

def parcelTest (ok : Bool) := regionalRow ok "Condition met."
inductive PartitionAsset where
  | landWithImprovements | undividedInterest | attachedImprovementsOnly
  deriving Repr, ToJson, FromJson, DecidableEq
inductive ParcelLien where
  | personalLeaseOrPossession (assessed : Nat)
  | specialAssessmentOrBond (principal authorizedInterest charges : Nat)
  | nonValueLevyOrOtherAuthorized (amount : Nat)
  | absent
  deriving Repr, ToJson, FromJson, DecidableEq
def parcelTaxRate (value ppm : Nat) := (value : Rat)*ppm/1000000
def lienAmount (rate : Nat) : ParcelLien → Rat
  | .personalLeaseOrPossession n => parcelTaxRate n rate
  | .specialAssessmentOrBond n i c => n+i+c
  | .nonValueLevyOrOtherAuthorized n => n
  | .absent => 0
structure SeparateTitle where
  property : PartitionAsset
  listedCurrent : Bool
  taxDefaulted : Bool
  powerOfSale : Bool
  rightTerminated : Bool
  describedInDulyExecutedRecordedDeedContractTrustMortgageOrFinalDecree : Bool
  separateCurrent : Bool
  separateAtDefault : Bool
  lien : ParcelLien
  deriving Repr, ToJson, FromJson
def partitionRoll (arrears : Bool) (s : SeparateTitle) :=
  if arrears then s.taxDefaulted && !s.rightTerminated else s.listedCurrent
def separateTitle (arrears : Bool) (s : SeparateTitle) :=
  partitionRoll arrears s && s.property != .attachedImprovementsOnly &&
    (s.describedInDulyExecutedRecordedDeedContractTrustMortgageOrFinalDecree ||
      (s.listedCurrent && s.separateCurrent) || (arrears && s.separateAtDefault))
def dividedTitleRows (src : String) (s : SeparateTitle) : Plan RegionalEffect :=
  let arrears := src == "4131" || src == "4132"
  let scope := partitionRoll arrears s
  let lien := s.lien != .absent
  if src == "4131" || src == "2801" then ⟨src,[
    regionalRow scope "Separate payment policy." ++ regionalRow (arrears && s.powerOfSale && s.rightTerminated)
      "Redemption right terminated.",
    regionalRow (scope && lien) "May satisfy and remove the lien.",
    regionalRow (separateTitle arrears s) (if arrears then "May redeem separately." else "May pay separately.")]⟩
  else ⟨src,[regionalRow true "Chapter definitions.",
    regionalRow (s.property == .attachedImprovementsOnly) "Keep with land.",
    regionalRow (s.property == .undividedInterest) "Separate parcel.",parcelTest lien]⟩
structure PartitionFiling where
  title : SeparateTitle
  affidavitOfInterest : Bool
  collectorFilesOnSeparateAssessment : Bool
  recordedInstrumentFactStated : Bool
  ownerNoticeRequired : Bool
  notified : Bool
  filed : Date
  fiscalStart : Nat
  countyMarchDeadline : Bool
  specialBond1911or1915AndCountyRequiresSplit : Bool
  requestedLandAndBondSplitCopyAttached : Bool
  retainPossessoryPersonalOrLeaseTax : Bool
  agencyCertificationForNonValueCharges : Bool
  conveyedOrRecombinationRequested : Bool
  lawfulFeeOrdinance : Bool
  processingCost : Nat
  assessmentsBillsAndPostageCost : Nat
  deriving Repr, ToJson, FromJson
def separateDeadline (p : PartitionFiling) : Date :=
  if p.countyMarchDeadline then ⟨p.fiscalStart+1,3,31⟩ else ⟨p.fiscalStart+1,6,30⟩
def partitionApplicant (a : Bool) (p : PartitionFiling) :=
  p.affidavitOfInterest || (a && p.collectorFilesOnSeparateAssessment && p.title.listedCurrent && p.title.separateCurrent)
def separatesFiling (a : Bool) (p : PartitionFiling) :=
  separateTitle a p.title && partitionApplicant a p && p.filed.valid &&
    p.recordedInstrumentFactStated && p.title.describedInDulyExecutedRecordedDeedContractTrustMortgageOrFinalDecree &&
    (a || (withinProgram ⟨p.fiscalStart,7,1⟩ (separateDeadline p) p.filed &&
      (!p.ownerNoticeRequired || p.notified) &&
      (!p.specialBond1911or1915AndCountyRequiresSplit || p.requestedLandAndBondSplitCopyAttached)))
def partitionFilingRows (src : String) (p : PartitionFiling) : Plan RegionalEffect :=
  let a := src == "4151"
  let ok := separatesFiling a p
  let common := [regionalRow ok "May apply to collector.",
    parcelTest (p.recordedInstrumentFactStated && p.title.describedInDulyExecutedRecordedDeedContractTrustMortgageOrFinalDecree) ++
      dueOn (!a) (separateDeadline p),
    regionalRow (ok && p.retainPossessoryPersonalOrLeaseTax) "Request to retain assessed lien on parcel.",
    regionalRow (ok && p.agencyCertificationForNonValueCharges) "Include certified amount by year."]
  let current := [parcelTest (!p.specialBond1911or1915AndCountyRequiresSplit || p.requestedLandAndBondSplitCopyAttached),
    regionalRow ok "Tax valuation only. Subject to land-use and subdivision law.",
    regionalRow (ok && p.title.property == .undividedInterest && !p.conveyedOrRecombinationRequested)
      "May continue separate assessment on later rolls."]
  let fee := p.processingCost+(if a then 0 else p.assessmentsBillsAndPostageCost)
  ⟨src,common ++ (if a then [] else current) ++
    [regionalAmount (p.filed.valid && p.lawfulFeeOrdinance) fee ++ regionalRow (!a && p.lawfulFeeOrdinance)
      "Actual-cost fee may be separately billed, billed in advance or collected on subsequent bills. Deposit in county general fund."]⟩
structure PartitionSurvey where
  filing : PartitionFiling
  perYearTotalAndParts : List (Nat × List Nat)
  lateMap : Bool
  singleSubdivisionParcelWithFinalMap : Bool
  countyMapExceptionByMajorityOrdinance : Bool
  countyNumberExceptionByMajorityOrdinance : Bool
  existingHomeSubdivision : Bool
  recordedRequiredMap : Bool
  waiverAndRequiredFindingSupplied : Bool
  nonresidentialWithCountyOwnedBonds : Bool
  countyAuthorizedProration : Bool
  collectorInstallmentAgreement : Bool
  assessorDeterminedAdequateSecurity : Bool
  deriving Repr, ToJson, FromJson
def partitionSurveyRows (src : String) (p : PartitionSurvey) : Plan RegionalEffect :=
  let a := src == "4153"
  let ok := separatesFiling a p.filing
  let v := p.perYearTotalAndParts
  let balanced := !v.isEmpty && (a || v.length == 1) && v.all fun (total,parts) => !parts.isEmpty && parts.sum == total
  let allowedMap := !p.lateMap || p.countyMapExceptionByMajorityOrdinance || p.singleSubdivisionParcelWithFinalMap
  let count := p.countyNumberExceptionByMajorityOrdinance || v.all (fun z => z.2.length ≤ 4)
  let home := !p.existingHomeSubdivision || p.recordedRequiredMap || p.waiverAndRequiredFindingSupplied
  let allow := ok && (a || (allowedMap && count && home))
  let prorate := p.nonresidentialWithCountyOwnedBonds && p.countyAuthorizedProration && !p.existingHomeSubdivision
  let current := [parcelTest allowedMap,parcelTest count,parcelTest home ++ regionalRow (!home)
    "No number, assessment or separate value pending recorded map or waiver finding.",
    regionalRow prorate "May prorate past taxes, liens, interest and penalties regardless of parcel count." ++
    regionalRow (prorate && p.collectorInstallmentAgreement)
      "Agreement replaces §66492 certificate. Record with map. Liens prorated and remain undischarged."]
  ⟨src,[regionalRow allow "Assessor values parcel and remainder in each applicable year." ++
    seek (allow && !balanced) "Reconcile post-separation valuations to original value each year."] ++
    (if a then [] else current) ++ [regionalRow (allow && balanced &&
      p.filing.retainPossessoryPersonalOrLeaseTax && p.assessorDeterminedAdequateSecurity)
        "Show personal, leasehold or possessory value opposite parcel value for each applicable year."]⟩
def dividedInterest : SeparateTitle := ⟨.undividedInterest,true,true,true,false,true,true,false,.personalLeaseOrPossession 500000⟩
def MarchPartition : PartitionFiling :=
  ⟨dividedInterest,true,false,true,true,true,⟨2025,3,31⟩,2024,true,false,false,true,true,false,true,1500,2200⟩
def countyPartition : PartitionSurvey :=
  ⟨MarchPartition,[(900000,[200000,700000])],true,false,true,false,false,true,false,false,false,false,true⟩
theorem parcel_map_application_limits :
    separatesFiling false MarchPartition ∧
    separatesFiling false {MarchPartition with filed := ⟨2025,4,1⟩} = false ∧
    separatesFiling true {MarchPartition with filed := ⟨2025,4,1⟩} ∧
    separateTitle true {dividedInterest with rightTerminated := true} = false := by decide +kernel
end TaxLaw.StateProcedureLaw
