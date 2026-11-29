import TaxLaw.MarketTransition
namespace TaxLaw.RetailExcise
open SourceReading Procedure Merchants Lean
def estimatedAddition (tax : Nat) :=
 max 50000 (California.ppm tax 250000)
theorem addition_floor (t : Nat) : 50000 ≤ estimatedAddition t := Nat.le_max_left ..
structure Seller where
 d : Date
 required : Bool
 licensed : Bool
 forSale : Bool
 knowinglyMisreportedTransfer : Bool
 dutyCents : Nat
 exciseCents : Nat
 additionalPenaltiesAndInterest : Nat
 signedStatementWithFacts : Bool
 agencyFindsCause : Bool
 agencyExercisesWaiver : Bool
def waived (x : Seller) :=
 x.signedStatementWithFacts && x.agencyFindsCause && x.agencyExercisesWaiver
def immediate (x : Seller) :=
 if !x.licensed && x.required && x.forSale then
  let principal := x.dutyCents+x.exciseCents
  principal+(if waived x then 0 else estimatedAddition principal)+x.additionalPenaltiesAndInterest
 else if x.d.stamp≥20230101 && x.licensed && x.knowinglyMisreportedTransfer then
  x.exciseCents+x.additionalPenaltiesAndInterest
 else 0
theorem waiver_preserves_tax (x : Seller) (a : x.licensed=false)
 (b : x.required=true) (c : x.forSale=true) (w : waived x=true) :
 immediate x = x.dutyCents+x.exciseCents+x.additionalPenaltiesAndInterest := by
 simp [immediate,a,b,c,w]
structure Officer where
 closed : Date
 authorityAwareByAuditComplianceOrDirectWriting : Option Date
 noticeMailed : Date
 competentEntityAndOfficerDuty : Bool
 obligationFailureToReportAndPayProven : Bool
 willfulFailure : Bool
 balanceIncludingAdditionsInControlPeriodCents : Nat
 deriving Repr,ToJson,FromJson
def ceiling8 (d : Date) := months (HistoricalLevies.monthFollowingEnd d) 96
def earlier3 (x : Officer) := x.authorityAwareByAuditComplianceOrDirectWriting.map
   (fun d => months (HistoricalLevies.monthFollowingEnd d) 36)
def cutoff (x : Officer) :=
 let end8 := ceiling8 x.closed
 match earlier3 x with
 | none => end8
 | some d => if d.stamp < end8.stamp then d else end8
def exposed (x : Officer) :=
 x.competentEntityAndOfficerDuty && x.obligationFailureToReportAndPayProven && x.willfulFailure
structure Liability where
 lastMailingDay : Date
 basisEstablished : Bool
 timely : Bool
 assessedCents : Nat
 deriving Repr,DecidableEq,ToJson
def personal (x : Officer) : Except String Liability := do
 if !x.closed.valid || !x.noticeMailed.valid || x.closed.stamp>x.noticeMailed.stamp ||
     x.authorityAwareByAuditComplianceOrDirectWriting.any
      (fun u => !u.valid || u.stamp<x.closed.stamp || u.stamp>x.noticeMailed.stamp) then throw "Verify knowledge and notice dates."
 let timely := decide (x.noticeMailed.stamp ≤ (cutoff x).stamp)
 return ⟨cutoff x,exposed x,timely,if exposed x && timely then x.balanceIncludingAdditionsInControlPeriodCents else 0⟩
def notice (directNotice : Bool) : Officer :=
 ⟨⟨2025,3,1⟩,if directNotice then some ⟨2025,3,31⟩ else none,⟨2028,5,2⟩,true,true,true,230000⟩
theorem absolute_cap (x : Officer) : (cutoff x).stamp ≤ (ceiling8 x.closed).stamp := by
 unfold cutoff; grind
def defaults_34013 : Article "CA:34013" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool × Nat × Bool =>
    let (d,licensed,remittanceEftFailure,licenseRequired,unpaidCents,facilitated) := q
    (d.year==2022 && licensed && remittanceEftFailure,d.year≥2022 && facilitated, if licenseRequired then (unpaidCents+1)/2 else 0,licenseRequired && unpaidCents>0))⟩
def disclosures_34013_1 : Article "CA:34013.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (registered,officialAgency,writtenRequest,collector,necessaryFunctions,privacyCompliant,licensingMOU) := q
    (registered,officialAgency && writtenRequest && collector, officialAgency && necessaryFunctions && privacyCompliant,licensingMOU))⟩
def initial_34014 : Article "CA:34014" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool =>
    let (d,retailer,distributor,subjectSecurity) := q
    (if d.stamp≥20230101 then retailer else distributor,0,subjectSecurity))⟩
def suspension_34014_1 : Article "CA:34014.1" :=
  ⟨onFacts (fun q : Bool × Nat × Bool × Bool × Bool × Bool =>
    let (violationOrSellerPermitOrLicenseLoss,properWrittenServiceDays,hearingHeld,previouslySuspended,previouslyRevoked,complianceSatisfactory) := q
    (violationOrSellerPermitOrLicenseLoss && properWrittenServiceDays≥10 && hearingHeld,!previouslyRevoked || complianceSatisfactory,if previouslySuspended || previouslyRevoked then 100 else 0))⟩
def immediate_34015_1 : Article "CA:34015.1" :=
  ⟨onFacts immediate⟩
def officer_34015_2 : Article "CA:34015.2" :=
  ⟨onFacts personal⟩
def presumed_34015_3 : Article "CA:34015.3" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Nat =>
    let (d,unrebuttedStatutoryPresumption,forSale,taxCents) := q
    if d.stamp≥20280101 && unrebuttedStatutoryPresumption && forSale then some (taxCents,estimatedAddition taxCents) else none)⟩
def inspection_34016 : Article "CA:34016" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (authorizedCredentialled,permittedPlaceAndPurpose,reasonableMannerAndTime,priorWithin24,refused) := q
    let permitted := authorizedCredentialled && permittedPlaceAndPurpose && reasonableMannerAndTime && !priorWithin24
    (permitted,if permitted && refused then some (5000,12) else none))⟩
end TaxLaw.RetailExcise
