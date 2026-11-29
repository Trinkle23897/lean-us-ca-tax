import TaxLaw.ForeignBenefit
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
structure ForeignActor where
  prescribedInformationRegulationEffectiveDays : Nat
  otherwiseExcepted : Bool
  citizenOrResidentBecomesOfficerDirector : Bool
  usPersonMeetsTen : Bool
  usAcquiresOrBecomesUS : Bool
  maxStockByVoteOrValueIncludingAttributionBP : Nat
  treated953cOrTheirUSOfficerDirector : Bool
def foreignStock (a : ForeignActor) :=
  a.prescribedInformationRegulationEffectiveDays≥90 && !a.otherwiseExcepted &&
   ((a.citizenOrResidentBecomesOfficerDirector && a.usPersonMeetsTen) ||
    (a.usAcquiresOrBecomesUS && a.maxStockByVoteOrValueIncludingAttributionBP≥1000) ||
      a.treated953cOrTheirUSOfficerDirector)
def changesStock : Article "US:6046" := ⟨onFacts foreignStock⟩
structure OverseasFirm where
  usAndNoRegulatoryException : Bool
  acquisitionOrDisposition : Bool
  highestBeforeOrAfterBP : Nat
  substantialProportionalChangeBP : Nat
def changesPart : Article "US:6046A" := ⟨onFacts (fun p : OverseasFirm =>
  p.usAndNoRegulatoryException && ((p.acquisitionOrDisposition && p.highestBeforeOrAfterBP≥1000) ||
    p.substantialProportionalChangeBP≥1000))⟩
def assignment : Article "US:6038E" :=
  ⟨direct (fun assignmentElectedByForeignProducer : Nat => [5001,5041,5051].contains assignmentElectedByForeignProducer)
    (fun _ => "Information to Secretary under covered subsection.")⟩
def january (y : Nat) : Date := ⟨y+1,1,31⟩
structure Exercise where
  year : Nat
  transferOnISOExercise : Bool
  recordedLegalTransferQualified423c : Bool
  firstByExerciser : Bool
  beneficiaryExcepted : Bool
def optionCopy (e : Exercise) :=
  !e.beneficiaryExcepted && (e.transferOnISOExercise || (e.recordedLegalTransferQualified423c && e.firstByExerciser))
def employeeShare : Article "US:6039" :=
  ⟨direct optionCopy (fun x => (if x.transferOnISOExercise then 3921 else 3922, january x.year))⟩
theorem no_repeat (e : Exercise) (notISO : !e.transferOnISOExercise) (second : !e.firstByExerciser) :
    optionCopy e = false := by simp at notISO second; simp [optionCopy,notISO,second]
def dissolve : Article "US:6043" :=
  ⟨direct (fun q : Date × Bool => q.2) (fun (resolution,_dissolutionOrWholeOrPartialLiquidation) =>
      California.Statute.plusDays 30 resolution)⟩
def acquisition : Article "US:6043A" :=
  ⟨direct (fun q : Nat × Bool => q.2) (fun (taxableAcquisitionYear,_namedShareholder) => january taxableAcquisitionYear)⟩
def fringeProgram : Article "US:6039D" :=
  ⟨direct (fun q : Nat × Bool × Bool => [79,105,106,125,127,129,137].contains q.1 && q.2.1 && !q.2.2)
    (fun (_sectionNo,_exclusionAppliesInYear,_waivedOrExcepted) => "Employer annual specified-plan return.")⟩
def native : Article "US:6039H" :=
  ⟨direct (fun settlement646Electing : Bool => settlement646Electing)
    (fun _ => "Trust attaches statement to return and provides copy to sponsoring Native Corporation.")⟩
def employerContract : Article "US:6039I" :=
  ⟨direct (fun q : Bool × List Date => q.1 && q.2.any (fun (d : Date) => d.stamp>20060817))
    (fun (_applicableHolder,_employerOwnedIssueDatesAfterExchangeAndMaterialChangeRules) =>
      "Annual policyholder return and records.")⟩
def commodity : Article "US:6039J" :=
  ⟨direct (fun cropLoanMarketGain : Nat => cropLoanMarketGain>0)
   (fun a => ("CCC Agriculture report and named taxpayer statement",a))⟩
def operativeQof (periodStart : Date) (qualified : Bool) := qualified && periodStart.stamp>20250704
def opportunity : Article "US:6039K" :=
  ⟨direct (fun q : Date × Bool => operativeQof q.1 q.2)
    (fun _ => "Annual QOF return and statement to identified (b)(8) persons.")⟩
def zoneBusiness : Article "US:6039L" :=
  ⟨direct (fun q : Date × Bool × Bool × Bool => operativeQof q.1 (q.2.1 || q.2.2.1 || q.2.2.2))
    (fun (_year,_fundTrade,_stock,_partnershipInterest) => "Applicable business statement to fund, including rural analog.")⟩
theorem not_calendar_2025 (q : Bool) : operativeQof ⟨2025,1,1⟩ q = false := by cases q <;> decide
def planOwner : Article "US:6047" :=
  ⟨direct (fun qualifiedExemptTrustWithOwnerEmployeeContributions : Bool =>
    qualifiedExemptTrustWithOwnerEmployeeContributions) (fun _ => "Trustee makes prescribed returns.")⟩
end TaxLaw.ReturnsData
