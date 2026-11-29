import TaxLaw.CollectionExempt
namespace TaxLaw.DueProcess
open SourceReading Procedure Merchants Lean
structure Attachment where
  assessed : Date
  specificUSDate : Option Date
  neglectsOrRefusesAfterDemand : Bool
  tax : Nat
  extrasIncludingCosts : Nat
  collectionUnenforceableOrSatisfied : Bool
def active (q : Attachment) :=
  q.neglectsOrRefusesAfterDemand && !q.collectionUnenforceableOrSatisfied
def liabilityInterest : Article "US:6321" :=
  ⟨direct active (fun q => (q.tax+q.extrasIncludingCosts,"All property and rights to property"))⟩
def timingOfLien : Article "US:6322" :=
  ⟨direct active (fun q => q.specificUSDate.getD q.assessed)⟩
def protectedAcquirer : Article "US:6323" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
     let (buyerSecuredMechanicOrJudgment,properFilingBeforeInterest,otherwiseProtected) := q
     otherwiseProtected || (buyerSecuredMechanicOrJudgment && !properFilingBeforeInterest))⟩
def tenYearLien : Article "US:6324" :=
  ⟨direct (fun q : Date × Bool => !q.2)
    (fun (deathOrGift,_dischargedUnenforceableOrOtherwiseDivested) => months deathOrGift 120)⟩
def collateralCeiling : Article "US:6324A" :=
  ⟨direct (fun q : Bool × Nat × Nat => q.1)
     (fun (_validElectionsAndAgreement6166,deferred,requiredInterestFirstFourYears) =>
        deferred+requiredInterestFirstFourYears)⟩
def specialUse : Article "US:6324B" :=
  ⟨direct (fun q : Bool × Date × Nat × Bool => q.1 && !q.2.2.2)
     (fun (_realEstate2032A,electionFiled,taxDifference,_satisfiedTimeBarredOrNoFutureLiabilityEstablished) =>
       (electionFiled,taxDifference))⟩
def errorInNotice : Article "US:6326" :=
  ⟨direct (fun q : Bool × Date => q.1)
    (fun (_erroneousFiling,determination) => ("Expedite release certificate. Target if practicable",days 14 determination))⟩
def reference : Article "US:6327" :=
  ⟨Remedy.references ["5004","11 USC 523","11 USC 545, 724","11 USC 1328","28 USC 2410","31 USC 3713(a)"]⟩
inductive Recorded where
  | filed (date paymentDueWithExtensions established : Date)
  | inJeopardy (notice : Date)
  | other (assessmentFinal : Date)
def dueForLien : Recorded → Date
  | .filed d pay recorded => if d.stamp≤pay.stamp then Remedy.laterDate recorded (days 1 pay) else recorded
  | .inJeopardy d | .other d => d
structure StateLiability where
  stage : Recorded
  failedToPayWhenDue : Bool
  subjectTo362 : Bool
  nondischargeable : Bool
  propertyReturnedToDebtor : Bool
def attaches (x : StateLiability) :=
  x.failedToPayWhenDue && (!x.subjectTo362 || (x.nondischargeable && x.propertyReturnedToDebtor))
def noticeCA : Article "CA:19221" := ⟨direct attaches (fun r => dueForLien r.stage)⟩
theorem automatic_stay (x : StateLiability) (a : x.subjectTo362) (b : !x.propertyReturnedToDebtor) :
    attaches x = false := by simp at b; simp [attaches,a,b]
def unpaidDraft : Article "CA:19222" :=
  ⟨direct (fun q : Bool × Nat => q.1)
   (fun (_coveredUnpaidGuaranteedInstrument,n) => (n,"Additional lien on all issuer or drawee assets as specified."))⟩
def onTrust : Article "CA:19223" :=
  ⟨direct (fun q : Bool × Bool × Nat => q.1 && q.2.1 && q.2.2≥1)
    (fun (_grantorTaxOnTrust,_recordedOrFiled,_fiduciariesNotified) =>
     "County real and personal trust property now or acquired before lien expiry.")⟩
def service : Article "CA:19224" :=
  ⟨onFacts (fun q : Bool × Bool => let (personal,conformingMail) := q
    personal || conformingMail)⟩
end TaxLaw.DueProcess
