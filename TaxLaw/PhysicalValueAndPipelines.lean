import TaxLaw.CentralEscapeAdjustments
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure RecordedProperty where
  year : Nat
  medium : AssetSitus.Media
  motionPicture : Bool
  soundActionOrCopies : Bool
  computerInstructionsProcessOrDocumentation : Bool
  managesCpuMemoryIoAndPrograms : Bool
  businessOrProfessionalRecord : Bool
  bookOrMicrofilmedOldNewspaper : Bool
  inventoryHeldForSale : Bool
  purchasedFromOrdinaryInventory : Bool
  soldOnlyWithBusiness : Bool
  otherTangible : Bool
  deriving Repr, ToJson, FromJson
def recordedRows (src : String) (x : RecordedProperty) : Plan RegionalEffect :=
  let medium := {x.medium with fundamentalNecessary := x.medium.fundamentalNecessary && x.managesCpuMemoryIoAndPrograms}
  let material := medium.hardwareMedia
  let movie := x.motionPicture && x.soundActionOrCopies
  let program := x.computerInstructionsProcessOrDocumentation
  let software := program && x.year≥1972
  let basic := program && AssetSitus.basic medium
  let business := x.businessOrProfessionalRecord
  let excepted := x.bookOrMicrofilmedOldNewspaper || x.purchasedFromOrdinaryInventory ||
    (x.inventoryHeldForSale && !x.soldOnlyWithBusiness)
  match src with
  | "988" => ⟨src,[regionalAmount movie material,regionalRow x.motionPicture "Any distribution method, finished or unfinished.",
      regionalRow movie "Includes recordings of sound or action on tangible media and their copies, in any form."]⟩
  | "995" => ⟨src,[regionalAmount software (AssetSitus.assessedMedia medium),
      regionalRow software "Any form of storage medium.",parcelTest program]⟩
  | "995.2" => ⟨src,[regionalRow basic "Basic operational program.",parcelTest (program && x.managesCpuMemoryIoAndPrograms),
      regionalRow (program && !basic) "Exclude noncontrol processing and individual user solutions.",
      regionalRow basic "Includes device control, loading, transitions, memory, concurrency and data protection."]⟩
  | _ => ⟨src,[regionalAmount (business && !excepted && !software) material,
      regionalRow business "Includes documents, recorded data, research, calculations and indices.",
      regionalRow (business && excepted) "Full cash valuation allowed." ++ regionalAmount (business && software) (AssetSitus.assessedMedia medium),
      regionalRow (x.otherTangible && !business) "May consider research, engineering or similar costs."]⟩
def recordedAsset : RecordedProperty :=
  ⟨2025,⟨.control,true,false,8500,12000⟩,false,false,true,true,false,false,false,false,false,false⟩
structure RollingEquipment where
  husbandry410To414 : Bool
  steelOrTrack : Bool
  registeredAndLicensed : Bool
  rubber : Bool
  permit35780 : Bool
  craneOrCommercial : Bool
  yearOfFee : Nat
  paid : Date
  lien : Date
  partFiveFee : Nat
  propertyTax : Nat
  deriving Repr, ToJson, FromJson
def equipmentRows (src : String) (x : RollingEquipment) : Plan RegionalEffect :=
  let fee := if x.yearOfFee == x.lien.year && x.paid.stamp<x.lien.stamp then x.partFiveFee else 0
  let answer := AssetSitus.equipment x.husbandry410To414 x.steelOrTrack x.registeredAndLicensed x.rubber
    x.permit35780 x.craneOrCommercial x.propertyTax fee
  let assessed := answer.any Prod.fst
  ⟨src,[regionalRow x.husbandry410To414 "Apply husbandry exception.",
    regionalRow (assessed && x.steelOrTrack) "No vehicle license fee. Assess where situated on lien date.",
    regionalRow (assessed && x.rubber) "Assess at lien-date situs, allowing license fee credit." ++
      regionalAmount (assessed && x.rubber) (answer.getD (false,0)).2,
    regionalRow (answer.any (fun a => !a.1)) "No additional property assessment."]⟩
def containerRows (src : String) (x : Bool × Bool × Bool × Bool × Nat × Nat × Nat) : Plan RegionalEffect :=
  let (softDrinkReturned,holdsOnLien,independentDuty,depositAndUsed,cost,depreciation,charge) := x
  let held := softDrinkReturned && holdsOnLien
  let amount := AssetSitus.bottle independentDuty held depositAndUsed cost depreciation charge
  ⟨src,[regionalRow (held && !independentDuty) "Assess possessor. Optional return for deposit creates no duty.",
        regionalAmount amount.isSome (amount.getD 0),parcelTest softDrinkReturned]⟩
def sharedIntervalRows (src : String) (x : Bool × Nat × Int × Option Nat × Bool × Nat) : Plan RegionalEffect :=
  let (estateOrUse,similarWhole,timeAdjustment,alternativeRealOnly,changedOwner,fairValue) := x
  let total := alternativeRealOnly.getD ((similarWhole : Int)+timeAdjustment).toNat
  ⟨src,[regionalRow estateOrUse "Exclude exchange rights, services and memberships. Aggregate real property only." ++ regionalAmount estateOrUse total,
    regionalRow (estateOrUse && !changedOwner) "Creation or transfer does not authorize reassessment.",
    regionalRow estateOrUse "Interest within Business and Professions Code 11212(x).",
    seek (estateOrUse && total<fairValue) "Reconcile with section 401 fair market value."]⟩
def assessorConductRows (src : String) (x : Bool × Bool × Bool × Bool × Bool × Bool) : Plan RegionalEffect :=
  let (assessor,privateConflict,privateTaxAdviceCompensationOrGift,agFinds,supervisorsFind,assessorFinds) := x
  let conflict := privateConflict || privateTaxAdviceCompensationOrGift
  ⟨src,[regionalRow conflict "Incompatible occupation or conflicting gainful activity prohibited.",
    regionalRow (conflict && assessor && (agFinds || supervisorsFind)) "Malfeasance in office.",
    regionalRow (conflict && !assessor && (agFinds || assessorFinds)) "Grounds for dismissal by assessor."]⟩
def mapDisplayRows (src : String) (q : Bool × Bool) : Plan RegionalEffect :=
  ⟨src,[regionalRow true "Use board book, blank and map forms.",regionalRow q.1 "Index map book by owner.",
    regionalRow q.2 "Show improvements and assessed value."]⟩

structure PipelineHistory where
  segment : CountyMarket.Segment
  intercountyPlacedInterest : Bool
  originallySeparateDifferentMethod : Bool
  boardFirst1984OrLaterClass : Nat
  assessedCents : Nat
  challengeFeeInclusion : Bool
  challengeDoubleAssessment : Bool
  challengeSeverability : Bool
  originalPlaintiff : Bool
  escapeIssued : Option Date
  demand : Option Date
  paid : Option Date
  defaultTime : Date
  asOf : Date
  deriving Repr, ToJson, FromJson
def pipelineRows (src : String) (x : PipelineHistory) : Plan RegionalEffect :=
  let q := x.segment
  let eligible := x.intercountyPlacedInterest && !x.originallySeparateDifferentMethod
  let applies := eligible && CountyMarket.inPeriod q.fiscalStart
  let basis := {q with statutoryClass := x.boardFirst1984OrLaterClass}
  let computed := CountyMarket.calculation basis
  let schedule := applies && (CountyMarket.evalSegment basis).isOk
  let cat := basis.statutoryClass
  let amount := computed.scheduleCents
  let matchAmount := if computed.maximumOnly then decide (x.assessedCents≤amount) else x.assessedCents == amount
  let proper := schedule && q.assessmentUsesMethod && cat == q.statutoryClass && matchAmount
  let different := applies && (!q.assessmentUsesMethod || (schedule && !proper))
  let unit := fun b => regionalAmount (schedule && b) (CountyMarket.base cat * 100)
  let reduc := schedule && q.removalFinding != .none
  let issue := proper && q.fiscalStart≤1996 && x.escapeIssued.any (fun e => 19960101≤e.stamp && e.stamp<20000101)
  let escape := issue && (x.originalPlaintiff || q.fiscalStart≥1989)
  let due := x.demand.map (California.Statute.plusDays 45)
  let timely := due.any (fun d => x.paid.any (fun p => p.stamp≤d.stamp))
  let late := applies && due.any (fun d => d.stamp < x.asOf.stamp) && !timely
  ⟨src,[regionalRow (proper && !q.valueRebutted) "Rebuttable full cash value even following reappraisal event." ++
      seek (applies && !schedule) "Verify historic category, prior settlement, inflation, pipelines and abandonment finding.",
    regionalAmount schedule computed.baseYearCents,unit (cat == 1),unit (cat == 2),unit (cat≥3),
    regionalRow schedule "Apply BOE density categories.",parcelTest (cat == 1),parcelTest (cat == 2),parcelTest (cat≥3 && cat≤5),
    parcelTest (cat == q.statutoryClass),regionalAmount (schedule && !reduc) amount,
    regionalRow (reduc && q.removalFinding == .oneRecognizedIncrement) "Maximum after last increment reduction." ++
      regionalAmount (reduc && q.removalFinding == .oneRecognizedIncrement) amount,
    regionalRow (reduc && q.removalFinding == .all) "Maximum after all abandoned." ++ regionalAmount (reduc && q.removalFinding == .all) amount,
    regionalRow (proper && q.pendingRightToAssessSuit) "Dismiss pending right-to-assess suit with prejudice for those rights-of-way.",
    regionalRow proper "Right-to-assess challenge resolved and barred for this year even after ownership, construction or decline.",
    regionalRow different "No presumption. May challenge authority or valuation administratively or judicially.",
    parcelTest x.challengeFeeInclusion,parcelTest x.challengeDoubleAssessment,parcelTest x.challengeSeverability,
    regionalRow escape "Special escape assessment permitted.",parcelTest (escape && x.originalPlaintiff),
    parcelTest (escape && !x.originalPlaintiff),regionalRow escape "No section 532 penalty or interest." ++
      deadlineOptionRow (applies && x.demand.isSome) due ++ regionalRow (applies && timely) "No late penalty or interest." ++
      regionalRow late "Delinquent after 45 days." ++
      regionalRow (late && x.asOf.stamp≥x.defaultTime.stamp && !x.paid.any (fun d => d.stamp≤x.defaultTime.stamp))
        "Transfer unpaid tax, penalty and costs to unsecured roll.",
    parcelTest eligible,regionalRow (x.asOf.stamp≥20270101) "Snapshot repealed. Historical calculations only."]⟩
def pipelineExample : PipelineHistory :=
  let q := CountyMarket.runOfPipes .oneRecognizedIncrement
  ⟨q,true,false,2,(CountyMarket.calculation q).scheduleCents,false,true,false,false,none,
   some ⟨2025,12,1⟩,none,⟨2026,7,1⟩,⟨2026,2,10⟩⟩
theorem treatment_of_last_increment :
    CountyMarket.eighths 5 .none = 16 ∧ CountyMarket.eighths 5 .oneRecognizedIncrement = 13 ∧
    CountyMarket.eighths 5 .all = 2 := by decide
end TaxLaw.StateProcedureLaw
