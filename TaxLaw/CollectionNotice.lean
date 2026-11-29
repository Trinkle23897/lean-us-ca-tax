import TaxLaw.Foreclosed
namespace TaxLaw.DueProcess
open SourceReading Procedure Merchants Lean
def federalTax : Article "US:6301" :=
  ⟨direct (fun imposedByInternalRevenueLaw : Bool => imposedByInternalRevenueLaw)
     (fun _ => "Secretary shall collect")⟩
structure Demand where
  assessed : Date
  issued : Date
  lastDateForPaymentApartFromNewClause : Date
  extendedThrough7508A : Option Date
  delayBelievedJeopardizing : Bool
  asSoonAsPracticableConformingMethodAmountAndDemand : Bool
  deriving ToJson,FromJson,Repr
structure Timing where
  mustUseNewDisasterRule : Bool
  paymentCutoff : Date
  nominalNoticeDeadline : Date
  demandTooEarly : Bool
  conformsToBothTests : Bool
  deriving Repr,ToJson,DecidableEq
def assessNotice (x : Demand) : Timing :=
  let newer := decide (x.issued.stamp > (⟨2025,12,26⟩ : Date).stamp)
  let d := if newer then Remedy.laterDate x.lastDateForPaymentApartFromNewClause
      (x.extendedThrough7508A.getD x.lastDateForPaymentApartFromNewClause)
    else x.lastDateForPaymentApartFromNewClause
  let byDate := days 60 x.assessed
  let early := !x.delayBelievedJeopardizing && x.assessed.stamp<d.stamp && x.issued.stamp≤d.stamp
  ⟨newer,d,byDate,early,!early && x.issued.stamp≥x.assessed.stamp &&
    x.issued.stamp≤byDate.stamp && x.asSoonAsPracticableConformingMethodAmountAndDemand⟩
def afterAssessment : Article "US:6303" := ⟨onFacts assessNotice⟩
theorem not_retroactive (x : Demand) (cut : x.issued.stamp ≤ (⟨2025,12,26⟩ : Date).stamp) :
   (assessNotice x).paymentCutoff = x.lastDateForPaymentApartFromNewClause := by
  simp [assessNotice,show ¬ x.issued.stamp > (⟨2025,12,26⟩ : Date).stamp by omega]
structure Contact where
  directPriorConsentOrCourtPermission : Bool
  unusualOrKnownInconvenient : Bool
  representativeKnownAndContactAvailable : Bool
  nonresponseOrRepresentativeConsents : Bool
  employerBarAtWorkKnownOrKnowable : Bool
  harassmentOppressionOrAbuse : Bool
def forbidden (x : Contact) :=
  x.harassmentOppressionOrAbuse || (!x.directPriorConsentOrCourtPermission &&
    (x.unusualOrKnownInconvenient || (x.representativeKnownAndContactAvailable &&
    !x.nonresponseOrRepresentativeConsents) || x.employerBarAtWorkKnownOrKnowable))
def communication : Article "US:6304" := ⟨onFacts forbidden⟩
theorem abuse_not_excused (x : Contact) (h : x.harassmentOppressionOrAbuse) :
    forbidden x = true := by simp [forbidden,h]
structure DebtReferral where
  outstandingPotentiallyCollectible : Bool
  removedLackOfResourcesOrUnableToLocate : Bool
  unassignedMoreThanTwoYearsAfterAssessment : Bool
  assignedNoCollectionInteractionDays : Option Nat
  pendingOrActiveAgreementOrOffer : Bool
  innocentSpouseCase : Bool
  identifiedDeceasedMinorCombatIdentityOrDisability : Bool
  identifiedLatestIndividualAGIAndPoverty : Option (Int × Nat)
  examinationLitigationInvestigationLevyOrProperAppeal : Bool
def barredReferral (x : DebtReferral) :=
  x.pendingOrActiveAgreementOrOffer || x.innocentSpouseCase ||
  x.identifiedDeceasedMinorCombatIdentityOrDisability ||
  x.identifiedLatestIndividualAGIAndPoverty.any (fun (agi,level) => agi ≤ 2*(level:Int)) ||
  x.examinationLitigationInvestigationLevyOrProperAppeal
def referralRequired (x : DebtReferral) :=
  x.outstandingPotentiallyCollectible && !barredReferral x && (x.removedLackOfResourcesOrUnableToLocate ||
  x.unassignedMoreThanTwoYearsAfterAssessment || x.assignedNoCollectionInteractionDays.any (· > 365))
def agencyWork : Article "US:6306" := ⟨onFacts (fun x => (referralRequired x,barredReferral x))⟩
theorem poverty_exclusion (x : DebtReferral) (agi : Int) (level : Nat)
   (v : x.identifiedLatestIndividualAGIAndPoverty = some (agi,level)) (low : agi≤2*(level:Int)) :
   referralRequired x = false := by simp [referralRequired,barredReferral,v,low]
def complianceStaff : Article "US:6307" :=
  ⟨onFacts (fun q : Nat × Nat × Bool × Bool =>
    let (collections,transfer,onlyRetained6306e2,onlyProgramAndNoOtherPersonnelFunds) := q
    onlyRetained6306e2 && 4*transfer≤collections && onlyProgramAndNoOtherPersonnelFunds)⟩
def supportOrder : Article "US:6305" :=
  ⟨direct (fun q : Bool × Nat => q.1)
     (fun (_hhs452bCertification,n) => (n,"Assess and collect with statutory exceptions. No federal review under (b)."))⟩
def chargedBack : Article "US:6311" :=
  ⟨direct (fun x : Bool × Nat => x.1) (fun (_unpaidOrReversed,value) => value)⟩
def toCent (n d : Nat) := (n*2+d)/(d*2)
def fractions : Article "US:6313" :=
  ⟨direct (fun x : Nat × Nat => x.2>0) (fun x => toCent x.1 x.2)⟩
def receipts : Article "US:6314" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
      let (requested,inPaymentForOrInLieuOfStamp,chapter11) := q
      if !requested || inPaymentForOrInLieuOfStamp then 0 else if chapter11 then 2 else 1)⟩
def onAccount := direct (fun q : Nat × Nat × Nat => q.1 == q.2.1)
   (fun (_yearForWhichPaymentMade,_taxYear,paidAmount) => paidAmount)
def incomeInstallment : Article "US:6315" := ⟨onAccount⟩
def foreignCurrency : Article "US:6316" :=
  ⟨direct (fun withinRegulations : Bool => withinRegulations) (fun _ => "May permit")⟩
def unemployment : Article "US:6317" := ⟨onAccount⟩
def testDemand (x : Demand) : Except String Timing :=
  if !(x.assessed.valid2025 && x.issued.valid2025 && x.lastDateForPaymentApartFromNewClause.valid) ||
     x.extendedThrough7508A.any (fun d => !d.valid || d.stamp < x.lastDateForPaymentApartFromNewClause.stamp) then
    .error "Use verified dates, 2025 assessment and notice and no other extension."
  else .ok (assessNotice x)
def flood (day : Nat) (urgent : Bool) : Demand :=
  ⟨⟨2025,11,30⟩,⟨2025,12,day⟩,⟨2025,12,15⟩,some ⟨2026,1,20⟩,urgent,true⟩
end TaxLaw.DueProcess
