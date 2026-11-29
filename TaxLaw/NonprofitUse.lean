import TaxLaw.MedianIncomes
namespace TaxLaw.WelfareLand
open SourceReading Procedure Merchants Lean
/-- §214(a) ordinary route. "Not for profit" may be established even
    without the hospital's revenue safe harbor. No inference from status
    under IRC §501 alone. The caller resolves all statutory deemed uses. -/
structure Nonprofit where
  eligibleOrgOwnerAndOperatorExclusivelyExemptUse : Bool
  exemptionDeterminationAndFiledClearance : Bool
  notForProfitIndependently : Bool
  hospital : Bool
  adjustedPriorOperatingRevenue : Nat
  adjustedPriorOperatingExpenses : Nat
  noPrivateInurement : Bool
  necessaryActualUseAfterDisregards : Bool
  noForbiddenBenefit : Bool
  noForbiddenSocialOrFraternalUse : Bool
  irrevocableDocuments : Bool
  properDissolutionExceptPossibleReversion : Bool
  titleReversion : Bool
  yearsExclusivelyCharitableOrHospital : Nat
  scientific : Bool
  medicalResearch : Bool
  congressionalCharter : Bool
  researchObjectivesBenefitCommunity : Bool
  deriving Repr,ToJson,FromJson
def hospitalSafe (x : Nonprofit) := x.hospital &&
    x.adjustedPriorOperatingRevenue*10 ≤ 11*x.adjustedPriorOperatingExpenses
def reverter (x : Nonprofit) :=
 !x.titleReversion || x.yearsExclusivelyCharitableOrHospital≥30
def primary (x : Nonprofit) :=
 x.eligibleOrgOwnerAndOperatorExclusivelyExemptUse && x.exemptionDeterminationAndFiledClearance &&
 (x.notForProfitIndependently || hospitalSafe x) && x.noPrivateInurement &&
 x.necessaryActualUseAfterDisregards && x.noForbiddenBenefit && x.noForbiddenSocialOrFraternalUse &&
 x.irrevocableDocuments && x.properDissolutionExceptPossibleReversion && reverter x &&
 (!x.scientific || (x.researchObjectivesBenefitCommunity && (x.medicalResearch || x.congressionalCharter)))
theorem federal_status_insufficient (p : Nonprofit) (benefit : p.noPrivateInurement=false) :
 primary p=false := by simp [primary,benefit]
theorem medical_charter_exception (p : Nonprofit) (h : p.medicalResearch) :
 primary {p with congressionalCharter:=true} = primary {p with congressionalCharter:=false} := by
 simp [primary,reverter,hospitalSafe,h]
def stripOccasionalFundraising (occasional allFiledValidOCC otherwiseEligible notUBTI advancesPurpose
     otherGroup subject511 : Bool) :=
 occasional && allFiledValidOCC && otherwiseEligible && notUBTI && advancesPurpose &&
    !(otherGroup && subject511)
def stripMeeting (incidental fundraiser meetsRequirements1To5 determinationFiled : Bool) (weeklyMax : Nat) :=
 incidental && !fundraiser && weeklyMax≤1 && meetsRequirements1To5 && determinationFiled
def redevelopment (completion : Date) (passed : Option Date) (decision : Date) (ordinary : Nat) :=
 let deadline := months completion 36
 if decision.stamp≤deadline.stamp || passed.any (fun d : Date => d.stamp≤deadline.stamp)
 then 0 else ordinary*5
def station (q : Bool × Bool × Bool × Bool × Bool × Bool) :=
 let (veteran,qualifies23701dOr501c3,qualifiesVeteranCategory,eligibleLedLLCWithRequiredLetters,
      specialException,certificateFiled) := q
 if specialException then none else
 some (certificateFiled && (if veteran then qualifiesVeteranCategory else qualifies23701dOr501c3 || eligibleLedLLCWithRequiredLetters))
def hospitalExample : Nonprofit :=
 ⟨true,true,false,true,1100,1000,true,true,true,true,true,true,false,0,false,false,false,false⟩
def cure : Article "CA:214.01" :=
  ⟨onFacts (fun q : Bool × Date × Option Date × Bool =>
    let (writtenNoticeSent,nextLien,compliantCertifiedAmendmentFiled,otherwiseEligible) := q
    writtenNoticeSent && otherwiseEligible && compliantCertifiedAmendmentFiled.any (fun d : Date => d.stamp≤nextLien.stamp))⟩
def sites : Article "CA:214.1" :=
  ⟨onFacts (fun q : Date × Bool =>
    let (date,facilitiesInConstructionDedicatedForExemptUseOrNecessaryLand) := q
    date.stamp≥19540301 && facilitiesInConstructionDedicatedForExemptUseOrNecessaryLand)⟩
def construction : Article "CA:214.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (demolitionToRebuildForEligiblePurpose,definiteOnsiteVisibleActivity,eligiblePlannedUse,unfinished,abandonmentFound,unavoidableReasonableDelayDespiteCareNoWillfulNeglect) := q
    demolitionToRebuildForEligiblePurpose || (definiteOnsiteVisibleActivity && eligiblePlannedUse && unfinished &&
     (!abandonmentFound || unavoidableReasonableDelayDespiteCareNoWillfulNeglect)))⟩
def ancient : Article "CA:214.3" :=
  ⟨onFacts reverter⟩
def belowCollege : Article "CA:214.4" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (attendanceExempts48222,enrolled,excused48221or48226) := q
    attendanceExempts48222 || excused48221or48226*2>enrolled)⟩
def schoolUse : Article "CA:214.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (onlyBelowOrMixedGrades,eligibleOwnerAndOperator,requirements214) := q
    onlyBelowOrMixedGrades && eligibleOwnerAndOperator && requirements214)⟩
def government : Article "CA:214.6" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Bool × Bool =>
    let (qualifyingOwnerLeaseAndUse,charges,usualExpenses,politicalSubdivision,here) := q
    qualifyingOwnerLeaseAndUse && charges≤usualExpenses && (!politicalSubdivision || here))⟩
def physicians : Article "CA:214.7" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (hospitalPhysicianUseOrFees,leasedGeneralPracticeOffice) := q
    hospitalPhysicianUseOrFees && !leasedGeneralPracticeOffice)⟩
def clearance : Article "CA:214.8" :=
  ⟨onFacts station⟩
def outpatient : Article "CA:214.9" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (childPsychiatryClinic,nonprofitQualifiedMultispecialty,preservedSubsidizedShare,rentedGeneralPracticeOffice) := q
    (childPsychiatryClinic || (nonprofitQualifiedMultispecialty && preservedSubsidizedShare)) && !rentedGeneralPracticeOffice)⟩
def publicSource : Article "CA:214.10" :=
  ⟨CivicProperty.institution "Entirely government funding alone does not disqualify an otherwise covered nonprofit education, social and jobs organization."⟩
def hospitalNeeds : Article "CA:214.11" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (nonprofitOwnsOperates,otherwiseQualified,exclusivelyServesExemptHospitalNeeds) := q
    nonprofitOwnsOperates && otherwiseQualified && exclusivelyServesExemptHospitalNeeds)⟩
def redevelopFourths : Article "CA:214.13" :=
  ⟨onFacts (fun q : Date × Option Date × Date × Nat =>
    let (completion,transferredToRequiredOwner,now,unassessedTaxes) := q
    redevelopment completion transferredToRequiredOwner now unassessedTaxes)⟩
def museum : Article "CA:214.14" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (activityRelatedReasonablyNecessaryIncidental,auxiliaryDonatedSaleStorageWithNetMuseumSupport) := q
    activityRelatedReasonablyNecessaryIncidental || auxiliaryDonatedSaleStorageWithNetMuseumSupport)⟩
end TaxLaw.WelfareLand
