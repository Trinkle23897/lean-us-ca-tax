import TaxLaw.SaleAgreement
namespace TaxLaw.DefaultSale
open SourceReading Procedure Merchants Lean
structure Trial where
 purchaserOrSuccessor : Bool
 allSubsequentTaxesPaid : Bool
 specifiedProceedingsAndServiceMet : Bool
 defendantDefaults : Bool
 proofRequired : Bool
 establishedAdverseInterest : Bool
 adverseArisesFromSpecial : Bool
 specialInferiorOrInvalid : Bool
 judgmentFinal : Bool
 certifiedDeliveredToTreasurer : Bool
 deriving Repr,ToJson,FromJson
structure Remedy where
 eligibleToFile : Bool
 establishAdverse : Bool
 maySellOrPartition : Bool
 quietTaxDeed : Bool
 directCancellation : Bool
 enterCancellation : Bool
 deriving Repr,ToJson,DecidableEq
def trial (x : Trial) : Remedy :=
 let start := x.purchaserOrSuccessor && x.allSubsequentTaxesPaid
 let grant := start && x.specifiedProceedingsAndServiceMet && (!x.defendantDefaults || x.proofRequired)
 let adverse := grant && x.establishedAdverseInterest
 let quiet := grant && !x.establishedAdverseInterest
 let cancel := adverse && x.adverseArisesFromSpecial || quiet && x.specialInferiorOrInvalid
 ⟨start,adverse,adverse,quiet,cancel,cancel && x.judgmentFinal && x.certifiedDeliveredToTreasurer⟩
theorem no_default_quiet (x : Trial) (h : x.defendantDefaults=true) (n : x.proofRequired=false) :
 (trial x).quietTaxDeed=false ∧ (trial x).establishAdverse=false := by simp [trial,h,n]
theorem no_conflicting_title (x : Trial) (h : (trial x).establishAdverse=true) :
 (trial x).quietTaxDeed=false := by simp [trial] at *; grind
def standing : Article "CA:3950" :=
  ⟨onFacts (fun x : Trial => (trial x).eligibleToFile)⟩
def knownClaimant : Article "CA:3951" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Date =>
    let (knownOrRecord,preDeed,special,determiningSpecial,sale) := q
    (knownOrRecord && preDeed && (!special || determiningSpecial),decide (sale.stamp<19840910)))⟩
def unknown : Article "CA:3952" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (unknownAdversePrior,prescribedDesignation,decedentNamed) := q
    (unknownAdversePrior,prescribedDesignation && decedentNamed))⟩
def unknownOrdinary : Article "CA:3953" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (unknownNonspecial,exact3953Form) := q
    !unknownNonspecial || exact3953Form)⟩
def specialLienName : Article "CA:3954" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (unknownSpecial,recordedLienDescriptionInForm) := q
    !unknownSpecial || recordedLienDescriptionInForm)⟩
def necessaryParties : Article "CA:3955" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (unknownClaimants,payeeIfAny,recordOwnersOrClaimants,treasurer) := q
    !unknownClaimants || (payeeIfAny && recordOwnersOrClaimants && treasurer))⟩
def pendence : Article "CA:3956" :=
  ⟨onFacts (fun q : Date × Date × Bool =>
    let (filed,recordedWhereSituated,properContents) := q
    properContents && noticeWindow 0 10 filed recordedWhereSituated)⟩
def summonsContents : Article "CA:3957" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (ccp41220,description,object,matchingDesignation) := q
    ccp41220 && description && object && matchingDesignation)⟩
def posting : Article "CA:3958" :=
  ⟨onFacts (fun q : Date × Date × Bool =>
    let (issued,posted,conspicuousOnProperty) := q
    conspicuousOnProperty && noticeWindow 0 30 issued posted)⟩
def knownService : Article "CA:3959" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (known,civilService) := q
    !known || civilService)⟩
def unknownService : Article "CA:3960" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (ccp41550,affidavitOfDiligenceIncludingHeirs) := q
    ccp41550 && affidavitOfDiligenceIncludingHeirs)⟩
def rightsByPublication : Article "CA:3961" :=
  ⟨onFacts (fun q : Bool × Date =>
    let (properService,finished) := q
    if properService then some (finished,"equivalent rights") else none)⟩
def noDefaultAlone : Article "CA:3962" :=
  ⟨onFacts (fun x : Trial => x.defendantDefaults && !x.proofRequired)⟩
def determineParties : Article "CA:3963" :=
  ⟨CivicProperty.institution "Court must determine rights of all parties at trial."⟩
def adverse : Article "CA:3964" :=
  ⟨onFacts (fun x : Trial => ((trial x).establishAdverse,(trial x).maySellOrPartition))⟩
def proceedsToTreasurer : Article "CA:3965" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (saleOrPartitionOrdered,unknownSpecialShare) := q
    if saleOrPartitionOrdered then some ("CCP 872.010 et seq.",unknownSpecialShare) else none)⟩
def securedRight : Article "CA:3966" :=
  ⟨onFacts (fun x : Trial => (trial x).establishAdverse && (trial x).directCancellation)⟩
def quiet : Article "CA:3967" :=
  ⟨onFacts (fun x : Trial => ((trial x).quietTaxDeed,(trial x).quietTaxDeed && (trial x).directCancellation))⟩
def binding : Article "CA:3968" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (finalDecree,coveredNamedUnknownOrHeirs,properlyServed) := q
    finalDecree && coveredNamedUnknownOrHeirs && properlyServed)⟩
def executeOrder : Article "CA:3969" :=
  ⟨onFacts (fun x : Trial => (trial x).enterCancellation)⟩
def cumulative : Article "CA:3970" :=
  ⟨CivicProperty.institution "Chapter remedy is cumulative. Other remedies and rights of action remain."⟩
def treasurer : Article "CA:3971" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (custodianCollectedFunds,cancelDuty) := q
    custodianCollectedFunds || cancelDuty)⟩
def specific : Article "CA:3972" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (improvementActLien,specificRealParcel) := q
    improvementActLien && specificRealParcel)⟩

def commercialExample (extended : Bool) : Parcel :=
 ⟨⟨2022,7,1⟩,⟨2025,9,2⟩,false,false,false,extended,false,none,false,none,false,false,true⟩
def earlyHouse (primary : Bool) : Parcel :=
 {commercialExample false with
   dwellingOrLandWithConstructedUnit:=true,
   intendedOrUsedPermanentOrZonedResidence:=true,housingRequest:=some ⟨true,true,true,primary,true,true⟩}
def noticeExample (augustMail : Nat) : Notice :=
 ⟨⟨2025,9,2⟩,some ⟨2025,8,1⟩,some ⟨2025,8,augustMail⟩,true,true,true,false,0,true⟩
def saleExample (service : Nat) : Auction :=
 ⟨⟨⟨2025,9,2⟩,⟨2025,9,2⟩,[⟨2025,9,1⟩],1020,some ⟨2025,9,5⟩⟩,
    some ⟨⟨2025,8,29⟩,1020⟩,some ⟨2025,8,27⟩,.fullPrice ⟨2025,9,5⟩,
    some (noticeExample service),true⟩
def redeemedExample : Auction :=
 {saleExample 8 with receivedFullOwnerPayoffBeforeOrDuringAttempt:=some ⟨⟨2025,8,29⟩,1019⟩,
                     outcome:=.notSold}
def failureExample : Auction := {saleExample 8 with outcome:=.missedCredit}
def noRightExample : Auction :=
 {saleExample 8 with irs:=some {noticeExample 8 with filedInProperPlace:=some ⟨2025,8,4⟩}}
def floorExample (current : Bool) : Offer :=
 ⟨800000,50000,200000,none,true,some 900000,current,950000,true,false,
                         some ⟨2024,8,30⟩,⟨2025,9,2⟩,true⟩
def welfareExample : Offer :=
 {floorExample false with approvedRepeatPriceSameOrNext:=none,welfareWithValidAppraisal:=some 20400001}
def hearing (lead : Nat) : Rescission :=
 ⟨true,false,false,true,false,true,true,lead,false,5000000,52346,true⟩
def cityDeal (year : Nat) (hearingAndProof : Bool) : Agreement :=
 ⟨⟨⟨year,2,5⟩,true,hearingAndProof,hearingAndProof,800000,800000,700000⟩,
  true,⟨year,2,10⟩,false,⟨year,3,10⟩,⟨⟨year,3,31⟩,1021⟩,none,true,true⟩
def beforeDeal : Agreement :=
 {cityDeal 2025 false with singleUnterminatedParcelPaidAt:=some ⟨⟨2025,3,31⟩,1020⟩}
def adverseTrial (anInterest requireProof : Bool) : Trial :=
 ⟨true,true,true,true,requireProof,anInterest,anInterest,!anInterest,true,true⟩
end TaxLaw.DefaultSale
