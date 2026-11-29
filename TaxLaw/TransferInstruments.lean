import TaxLaw.LocalWheels
namespace TaxLaw.LocalLevies
open SourceReading Procedure Merchants Lean
def withinFive (event signDeliverOrFile : Date) :=
 event.valid && signDeliverOrFile.valid && event.stamp≤signDeliverOrFile.stamp &&
 signDeliverOrFile.stamp≤(months event 60).stamp
inductive Ground where
 | security
 | governmentParty (takesTitle : Bool)
 | reorganization (bankruptcyEquityReceivershipOrMereChange : Bool) (approved : Date)
 | sec (requiredRecital specifiedProperty obeys : Bool)
 | partnerInterest (federallyContinues retains : Bool)
 | titleOnly (qualifyingEntities proportionalOwnersSame : Bool)
 | marital (communityRelatedDivision judgmentOrderOrContemplatedWriting signedRecital : Bool)
 | publicImmediateReconveyance
 | nonprofitFinancing (caPublicToNonprofit financedByOwnObligationsForUnit : Bool)
 | giftOrDeath
 | tribalReturn (feeSimpleQualifyingGrantee noCommerce onlySpecifiedUses : Bool)
 deriving Repr,FromJson,ToJson
def tribalVersion (d : Date) := d.valid && d.stamp≥20260927 && d.stamp<20310101
def exception (day : Date) : Ground → Option Bool
 | .security | .publicImmediateReconveyance | .giftOrDeath => some true
 | .governmentParty acquires => some acquires
 | .reorganization typeOK event => some (typeOK && withinFive event day)
 | .sec recital specific performed => some (recital && specific && performed)
 | .partnerInterest a b | .titleOnly a b | .nonprofitFinancing a b => some (a && b)
 | .marital prop order signed => some (prop && order && signed)
 | .tribalReturn a b c => if tribalVersion day then some (a && b && c) else none
theorem earlier_tribal_text_not_imputed (d : Date) (h : d.stamp<20260927) (a b c : Bool) :
 exception d (.tribalReturn a b c) = none := by simp [exception,tribalVersion,Nat.not_le_of_gt h]
theorem signature_required (d : Date) (x y : Bool) : exception d (.marital x y false) = some false := by
 simp [exception]
structure Foreclosure where
 toMortgageeFromMortgagorOrEquivalent : Bool
 requiredDetailsOnDeedOrPerjuryStatement : Bool
 unpaidPrincipal : Nat
 accruedInterest : Nat
 foreclosureCost : Nat
 deriving Repr,FromJson,ToJson
def excess (x : Foreclosure) (consideration : Nat) : Option Nat :=
 if !x.toMortgageeFromMortgagorOrEquivalent then some consideration
 else if !x.requiredDetailsOnDeedOrPerjuryStatement then none
 else some (consideration-(x.unpaidPrincipal+x.accruedInterest+x.foreclosureCost))
def partRealty (continued retained soleTitleProportional termination alreadyLevied : Bool)
 (fairMarket remainingDebt : Nat) :=
 if soleTitleProportional || (continued && retained) || (termination && alreadyLevied) then some 0
 else if termination then some (fairMarket-remainingDebt) else none
def act_11901 : Article "CA:11901" :=
  ⟨CivicProperty.institution "Documentary Transfer Tax Act"⟩
def county_11902 : Article "CA:11902" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (county,cityAndCounty) := q
    county || cityAndCounty)⟩
def recorder_11903 : Article "CA:11903" :=
  ⟨CivicProperty.institution "County recorder."⟩
def pays_11912 : Article "CA:11912" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (taxable,makes,signs,issues,beneficiary) := q
    taxable && (makes || signs || issues || beneficiary))⟩
def mobile_11913 : Article "CA:11913" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (installed18551,locallyTaxed) := q
    installed18551 && locallyTaxed)⟩
def security_11921 : Article "CA:11921" :=
  ⟨onFacts (fun writtenSecuresDebt : Bool => writtenSecuresDebt)⟩
def publicAcquisition_11922 : Article "CA:11922" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (specifiedParty,takesTitle) := q
    specifiedParty && takesTitle)⟩
def plan_11923 : Article "CA:11923" :=
  ⟨onFacts (fun q : Date × Bool × Date =>
    let (d,listed,approved) := q
    exception d (.reorganization listed approved))⟩
def sec_11924 : Article "CA:11924" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool =>
    let (d,appropriateUtilityOrder,enumerated,obedience) := q
    exception d (.sec appropriateUtilityOrder enumerated obedience))⟩
def entity_11925 : Article "CA:11925" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Nat × Nat =>
    let (continuesUnder708,holds,titleOnlyProportions,termination,alreadyLevied,fmv,liens) := q
    partRealty continuesUnder708 holds titleOnlyProportions termination alreadyLevied fmv liens)⟩
def debt_11926 : Article "CA:11926" :=
  ⟨onFacts (fun q : Foreclosure × Nat =>
    let (x,value) := q
    excess x value)⟩
def division_11927 : Article "CA:11927" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool =>
    let (d,requiredProperty,requiredOrderOrWrittenAgreement,eitherSpouseSigned) := q
    exception d (.marital requiredProperty requiredOrderOrWrittenAgreement eitherSpouseSigned))⟩
def reconvey_11928 : Article "CA:11928" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (caPublicGrantor,immediateReturnAgreement) := q
    caPublicGrantor && immediateReturnAgreement)⟩
def financing_11929 : Article "CA:11929" :=
  ⟨onFacts (fun q : Date × Bool × Bool =>
    let (d,stateToNonprofit,qualifyingDebt) := q
    exception d (.nonprofitFinancing stateToNonprofit qualifyingDebt))⟩
def gift_11930 : Article "CA:11930" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (interVivos,death,_toTrust) := q
    interVivos || death)⟩
def tribal_11930_5 : Article "CA:11930.5" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool =>
    let (d,eligibleAcquirerFeeSimple,prohibitsCommercial,authorizedUsesOnly) := q
    exception d (.tribalReturn eligibleAcquirerFeeSimple prohibitsCommercial authorizedUsesOnly))⟩
end TaxLaw.LocalLevies
