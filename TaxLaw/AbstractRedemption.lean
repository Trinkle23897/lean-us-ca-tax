import TaxLaw.SeparatedRedemption
namespace TaxLaw.OwnerRedemption
open SourceReading Procedure Merchants Lean
def conclusive (destroyed omitted recordedAtDestruction issuedRecentRecordedWithinYear : Bool) :=
 destroyed && omitted && !recordedAtDestruction && !issuedRecentRecordedWithinYear
theorem recorded_exception (d a b : Bool) : conclusive d a true b = false := by simp [conclusive]
def laterDate (a b : Date) := if a.stamp>b.stamp then a else b
def defense (destruction issuance : Date) (recorded : Option Date) (today : Date) :=
 let byDay := laterDate destruction (months issuance 12)
 if recorded.any (fun t => t.stamp≤byDay.stamp) then "no section 4379 bar"
 else if today.stamp≤byDay.stamp then "recording period open"
 else "deed claim barred, sole recourse within one year of bar is section 3729 refund"
def abstractForm : Article "CA:4372" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (allUnpaidInformation,controllerForm) := q
    allUnpaidInformation && controllerForm)⟩
def postEach : Article "CA:4373" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (defaultedUnpaid,year,defaultYear) := q
    if year>defaultYear then some defaultedUnpaid else none)⟩
def certify : Article "CA:4374" :=
  ⟨onFacts (fun completionOrInsertion : Bool => (completionOrInsertion,completionOrInsertion))⟩
def correct : Article "CA:4375" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (formDescriptionOrClerical,otherwiseRollEligible) := q
    formDescriptionOrClerical && otherwiseRollEligible)⟩
def evidence : Article "CA:4376" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (abstractOrCollectorCertifiedCopy,showsUnpaid) := q
    abstractOrCollectorCertifiedCopy && showsUnpaid)⟩
def destruction : Article "CA:4377" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Date =>
    let (supervisorsOrder,auditorCertified,compliant26205,substituteMonths,lienRemoved) := q
    (supervisorsOrder && auditorCertified && compliant26205 && substituteMonths≥144,months lienRemoved 24))⟩
def presumedSatisfied : Article "CA:4378" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (rolledAway,omitted,previouslyRecorded,protectedRecentDeed) := q
    conclusive rolledAway omitted previouslyRecorded protectedRecentDeed)⟩
def afterOmission : Article "CA:4379" :=
  ⟨onFacts (fun q : Bool × Date × Date × Option Date × Date =>
    let (destroyedAndOmitted,d,issued,recorded,today) := q
    if destroyedAndOmitted then some (defense d issued recorded today) else none)⟩

def payoffSample (minute : Nat) : Arrears :=
 ⟨2024,[⟨2024,600000⟩,⟨2025,400000⟩],102000,
  ⟨false,false,false,0,0,0,0⟩,150000,⟨⟨2025,9,2⟩,minute⟩,960,[⟨2025,9,1⟩],true,true⟩
def nearSite (distance : Nat) (timelyThroughJan : Bool) : Stage :=
 ⟨⟨2021,7,1⟩,1000000,250000,1,⟨2024,5,2⟩,⟨2025,10,1⟩,true,true,distance,timelyThroughJan,true⟩
def requestDeferred (year : Nat) (established : Bool) : Disaster :=
 ⟨⟨year,5,2⟩,⟨year,9,1⟩,true,established,true,true,false,false,0⟩
def missedAmount (buyer : Bool) (day : Nat) : ErrorClaim :=
 ⟨true,10500,⟨2021,9,3⟩,some ⟨2025,9,day⟩,⟨2025,10,20⟩,false,buyer,false,true⟩
def parcelSample (splitPersonal : Bool) : Parcels :=
 ⟨[⟨240000,10000,!splitPersonal,200000,1,4,1000000,100000,2000,12⟩],1500,100000,true⟩
end TaxLaw.OwnerRedemption
